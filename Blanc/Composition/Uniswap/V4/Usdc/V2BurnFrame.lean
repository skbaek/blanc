import Blanc.Composition.Uniswap.V4.Usdc.V2BoolFrame
import Blanc.Composition.Uniswap.V4.Usdc.V2BurnBody

/-! # Committed USDC burn calls under V2 and V2.1

The burn wrapper ends with STOP and consumes no returned value.
V1SupplyEffect.ledger and V1SupplyEffect.allowance apply directly. -/

namespace Blanc.V4.Usdc.RawBurnFrame

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.SolcPush (tag)

variable {c : Cert} {F : Frame.Run.Node} {w : World} {codes : UsdcCodes} {fork : Fork}
    {v : UsdcVersion} {code : ByteArray}

def argument (t : BoolFrame.Tags) : SFunc :=
  .dest (.next (.plain .pop) (.next (.plain .calldataload)
    (.next (tag t.entry) (.callNext t.index (.dest (.last .stop))))))

/-- A burn wrapper propagates any proved effect of its one-argument handler. -/
theorem stop (routes : Routes v c) (t : BoolFrame.Tags) {P : World → Prop}
    {mask : List Bool}
    (frame : UsdcFrame codes v fork F) (runtime : codes.code v = code)
    (certified : Cert.check code c = true)
    (selector : word F.start.context.calldata = 0x42966c68)
    (lookup : c.prog[routes.search.index 0x42966c68]? = some (BoolFrame.wrapper t 32 (argument t)))
    (checked : entriesNoFinish false c.prog mask = true) (marked : mask.getD t.index false = true)
    (body : ∀ {x y : Frame.Run.Node} {g : SFunc} {amount d : U256} {rest : List U256},
      c.prog[t.index]? = some g → SFunc.RunSpine c x g (some y) →
      x.start.context = F.start.context → x.start.state.stack = amount :: d :: rest →
      x.start.state.world = F.start.state.world → (⟨some F⟩ : SpineOrigin).At x →
      P y.start.state.world)
    (exit : exitWorld? F.exit = some w) : P w := by
  refine BoolFrame.decode routes t frame runtime certified selector lookup exit ?_
  intro x len d hs hc hst hm hw
  unfold argument at hs
  repeat step_spine_input
  refine LocatedFinish.call checked marked hs hc hst hw ?_
  intro g inner y got run ctx stack world loc cont _ pos
  exact (V1Walk.stopAfter (F := F) (Q := P) cont (body got run ctx stack world loc) pos).1

theorem burn (routes : Routes v c) (t : BoolFrame.Tags) (h : RawBurn.Tags)
    {mask : List Bool} {addIndex : Nat}
    (frame : UsdcFrame codes v fork F) (runtime : codes.code v = code)
    (certified : Cert.check code c = true)
    (selector : word F.start.context.calldata = 0x42966c68)
    (lookup : c.prog[routes.search.index 0x42966c68]? = some (BoolFrame.wrapper t 32 (argument t)))
    (checked : entriesNoFinish false c.prog mask = true) (marked : mask.getD t.index false = true)
    (found : c.prog[t.index]? = some (RawBurn.handler h))
    (arith : Arithmetic c addIndex h.subIndex) (fail : RawBurn.Failures h)
    (exit : exitWorld? F.exit = some w) :
    V1SupplyEffect F F.start.context.caller F.start.state.world w := by
  refine stop routes t (mask := mask) (P := V1SupplyEffect F F.start.context.caller F.start.state.world)
    frame runtime certified selector lookup checked marked ?_ exit
  intro x y g amount d rest got run ctx stack world loc
  cases Option.some.inj (got.symm.trans found)
  exact (RawBurn.run h arith fail run ctx (beq_iff_eq.mp frame.runsAs) stack world loc y rfl).2

open Blanc.Lift.Usdc.ImplV2 in
theorem v2Burn (frame : UsdcFrame codes .v2 fork F)
    (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code)
    (selector : word F.start.context.calldata = 0x42966c68)
    (exit : exitWorld? F.exit = some w) :
    V1SupplyEffect F F.start.context.caller F.start.state.world w := by
  let mask := (List.range cert.prog.length).map fun i => [5, 45, 78, 88, 93].contains i
  refine burn v2Routes ⟨(0x04, 0x70), (0x07, 0xfe), (0x21, 0x78), 45⟩ RawBurn.v2
    (mask := mask) frame runtime cert_check selector ?_ (by decide +kernel) (by decide +kernel)
    rfl v2Arithmetic RawBurn.v2Failures exit
  rfl

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21Burn (frame : UsdcFrame codes .v21 fork F)
    (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (selector : word F.start.context.calldata = 0x42966c68)
    (exit : exitWorld? F.exit = some w) :
    V1SupplyEffect F F.start.context.caller F.start.state.world w := by
  let mask := (List.range cert.prog.length).map fun i => [6, 47, 76, 86, 91].contains i
  refine burn v21Routes ⟨(0x04, 0x52), (0x08, 0x13), (0x20, 0xee), 47⟩ RawBurn.v21
    (mask := mask) frame runtime cert_check selector ?_ (by decide +kernel) (by decide +kernel)
    rfl v21Arithmetic RawBurn.v21Failures exit
  rfl

end Blanc.V4.Usdc.RawBurnFrame

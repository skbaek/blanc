import Blanc.Composition.Uniswap.V4.Usdc.V2BoolFrame
import Blanc.Composition.Uniswap.V4.Usdc.V2SpendBody

/-! # Committed USDC transferFrom calls under V2 and V2.1 -/

namespace Blanc.V4.Usdc.RawSpendFrame

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline

variable {c : Cert} {F : Frame.Run.Node} {w : World} {codes : UsdcCodes} {fork : Fork}

def Effect (F : Frame.Run.Node) (w : World) : Prop :=
  ∃ source target amount,
    V1SpendEffect F F.start.state.world w source target F.start.context.caller amount

theorem handler {i : Nat} (body : RawSpend.Effect c i)
    (asUsdc : F.start.context.recipient = usdc) : BoolFrame.ThreeEffect c i F (Effect F) := by
  intro x y f a b amount d rest got run ctx stack world loc
  obtain ⟨returned, paid⟩ := body got run ctx asUsdc stack world loc
  exact ⟨returned, _, _, _, paid⟩

open Blanc.Lift.Usdc.ImplV2 in
theorem v2Spend (frame : UsdcFrame codes .v2 fork F)
    (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code)
    (selector : word F.start.context.calldata = 0x23b872dd)
    (exit : exitWorld? F.exit = some w) : Effect F w := by
  let mask := (List.range cert.prog.length).map fun i => [5, 59, 74, 77, 78, 88, 93].contains i
  refine BoolFrame.three v2Routes ⟨(0x04, 0x07), (0x04, 0x88), (0x11, 0xf1), 59⟩
    (mask := mask) frame runtime cert_check selector ?_ (by decide +kernel) (by decide +kernel)
    (handler RawSpend.v2Effect (beq_iff_eq.mp frame.runsAs)) exit
  rfl

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21Spend (frame : UsdcFrame codes .v21 fork F)
    (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (selector : word F.start.context.calldata = 0x23b872dd)
    (exit : exitWorld? F.exit = some w) : Effect F w := by
  let mask := (List.range cert.prog.length).map fun i => [6, 58, 73, 75, 76, 86, 91].contains i
  refine BoolFrame.three v21Routes ⟨(0x03, 0xf1), (0x04, 0x6a), (0x10, 0xe9), 58⟩
    (mask := mask) frame runtime cert_check selector ?_ (by decide +kernel) (by decide +kernel)
    (handler RawSpend.v21Effect (beq_iff_eq.mp frame.runsAs)) exit
  rfl

theorem Effect.ledger (effect : Effect F w)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (covered : BalancesWithin usdcRawToken F.start.state.world (sload usdc F.start.state.world 11)) :
    BalancesWithin usdcRawToken w (sload usdc w 11) := by
  obtain ⟨_, _, _, spend⟩ := effect
  exact spend.ledger apart covered

/-- Reducing an allowance cannot turn a watched zero into a positive amount. -/
theorem Effect.allowance {owner spender : Address} (effect : Effect F w)
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)])
    (zero : usdcBook.allowance F.start.state.world owner spender = 0) :
    usdcBook.allowance w owner spender = 0 := by
  obtain ⟨_, _, _, spend⟩ := effect
  exact spend.allowance apart zero

end Blanc.V4.Usdc.RawSpendFrame

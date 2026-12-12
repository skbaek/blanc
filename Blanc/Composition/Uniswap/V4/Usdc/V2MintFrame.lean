import Blanc.Composition.Uniswap.V4.Usdc.V2BoolFrame
import Blanc.Composition.Uniswap.V4.Usdc.V2MintBody

/-! # Committed USDC mint calls under V2 and V2.1 -/

namespace Blanc.V4.Usdc.RawMintFrame

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline

variable {c : Cert} {F : Frame.Run.Node} {w : World} {codes : UsdcCodes} {fork : Fork}

def Effect (F : Frame.Run.Node) (w : World) : Prop :=
  ∃ target, V1MintEffect F target F.start.context.caller F.start.state.world w

theorem handler (t : RawMint.Tags) {i : Nat}
    (found : c.prog[i]? = some (RawMint.handler t))
    (arith : Arithmetic c t.addIndex t.subIndex) (fail : RawMint.Failures t)
    (asUsdc : F.start.context.recipient = usdc) : BoolFrame.TwoEffect c i F (Effect F) := by
  intro x y f a amount d rest got run ctx stack world loc
  cases Option.some.inj (got.symm.trans found)
  obtain ⟨returned, minted⟩ := RawMint.run t arith fail run ctx asUsdc stack world loc y rfl
  exact ⟨returned, a, minted⟩

open Blanc.Lift.Usdc.ImplV2 in
theorem v2Mint (frame : UsdcFrame codes .v2 fork F)
    (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code)
    (selector : word F.start.context.calldata = 0x40c10f19)
    (exit : exitWorld? F.exit = some w) : Effect F w := by
  let mask := (List.range cert.prog.length).map fun i => [5, 44, 77, 78, 88, 93].contains i
  refine BoolFrame.two v2Routes ⟨(0x04, 0x07), (0x07, 0xc5), (0x1d, 0x43), 44⟩
    (mask := mask) frame runtime cert_check selector ?_ (by decide +kernel) (by decide +kernel)
    (handler RawMint.v2 rfl v2Arithmetic RawMint.v2Failures (beq_iff_eq.mp frame.runsAs)) exit
  rfl

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21Mint (frame : UsdcFrame codes .v21 fork F)
    (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (selector : word F.start.context.calldata = 0x40c10f19)
    (exit : exitWorld? F.exit = some w) : Effect F w := by
  let mask := (List.range cert.prog.length).map fun i => [6, 46, 75, 76, 86, 91].contains i
  refine BoolFrame.two v21Routes ⟨(0x03, 0xf1), (0x07, 0xda), (0x1c, 0xb9), 46⟩
    (mask := mask) frame runtime cert_check selector ?_ (by decide +kernel) (by decide +kernel)
    (handler RawMint.v21 rfl v21Arithmetic RawMint.v21Failures (beq_iff_eq.mp frame.runsAs)) exit
  rfl

theorem Effect.ledger (effect : Effect F w)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (covered : BalancesWithin usdcRawToken F.start.state.world (sload usdc F.start.state.world 11)) :
    BalancesWithin usdcRawToken w (sload usdc w 11) := by
  obtain ⟨_, _, writes, quota⟩ := effect
  exact quota.ledger apart (writes.ledger apart covered)

theorem Effect.allowance {owner spender : Address} (effect : Effect F w)
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)]) :
    usdcBook.allowance w owner spender = usdcBook.allowance F.start.state.world owner spender := by
  obtain ⟨_, _, writes, quota⟩ := effect
  exact (quota.allowance apart).trans (writes.allowance apart)

end Blanc.V4.Usdc.RawMintFrame

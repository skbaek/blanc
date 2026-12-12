import Blanc.Lift.FreePtr.Entered
import Blanc.Lift.FreePtr.Usdc.UpgraderV2.Check
import Blanc.Lift.FreePtr.Usdc.UpgraderV2_1.Check
import Blanc.Lift.FreePtr.Usdc.UpgraderV2_2.Check
import Blanc.Lift.Usdc.UpgraderV2.Check
import Blanc.Lift.Usdc.UpgraderV2_1.Check
import Blanc.Lift.Usdc.UpgraderV2_2.Check

/-! # Free-pointer reads in the three historical USDC upgraders

The first two need no information about storage. V2.2 copies a dynamic array whose length
is in slot 5. The caller supplies the bound at every node on this frame's spine.
-/

namespace Blanc.V4.Usdc.UpgraderFreePtr

open Jaune Blanc.Lift Blanc.Lift.FreePtr

variable {F : Frame.Run.Node}

theorem v2 (entered : F.start.Entered) (gas : F.start.context.block.rules.stateGas = none)
    (hc : F.start.context.code = Blanc.Lift.Usdc.UpgraderV2.code) : SpineAll FpNodeObs F :=
  observations Blanc.Lift.Usdc.UpgraderV2.cert_check
    (fpCert_of_fpFrom (by decide +kernel) FreePtr.Usdc.UpgraderV2.fp_rest_0)
    entered gas hc fun _ _ _ _ h => by cases h

theorem v21 (entered : F.start.Entered) (gas : F.start.context.block.rules.stateGas = none)
    (hc : F.start.context.code = Blanc.Lift.Usdc.UpgraderV2_1.code) : SpineAll FpNodeObs F :=
  observations Blanc.Lift.Usdc.UpgraderV2_1.cert_check
    (fpCert_of_fpFrom (by decide +kernel) FreePtr.Usdc.UpgraderV2_1.fp_rest_0)
    entered gas hc fun _ _ _ _ h => by cases h

theorem v22 (entered : F.start.Entered) (gas : F.start.context.block.rules.stateGas = none)
    (hc : F.start.context.code = Blanc.Lift.Usdc.UpgraderV2_2.code)
    (size : ∀ z ∈ Frame.Run.spine F.run,
      ((z.start.state.world.state.get F.start.context.recipient).storage.get
        (5 : Nat).toU256).toNat ≤ 2 ^ 32) : SpineAll FpNodeObs F := by
  refine observations Blanc.Lift.Usdc.UpgraderV2_2.cert_check
    (fpCert_of_fpFrom (by decide +kernel) FreePtr.Usdc.UpgraderV2_2.fp_rest_0)
    entered gas hc ?_
  intro z hz k h hk
  simp only [List.lookup] at hk
  split at hk
  · rename_i heq
    cases hk
    have key : k = (5 : Nat).toU256 := U256.toNat_inj _ _ (by rw [eq_of_beq heq]; decide +kernel)
    rw [key, Blanc.Chain.spine_context F.run z hz]
    exact size z hz
  · cases hk

end Blanc.V4.Usdc.UpgraderFreePtr

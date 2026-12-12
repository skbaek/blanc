import Blanc.Chain.SpineVisitBounds
import Blanc.Lift.FreePtr.Run

/-! # Free-pointer observations for an entered frame of certified bytecode -/

namespace Blanc.Lift.FreePtr

open Jaune Blanc.Chain

/-- Every node on the spine of an entered frame has enough headroom for the checker. -/
theorem nodeOk_of_entered {F : Frame.Run.Node} (entered : F.start.Entered)
    (gas : F.start.context.block.rules.stateGas = none)
    (z : Frame.Run.Node) (hz : z ∈ Frame.Run.spine F.run) : NodeOk z := by
  refine ⟨?_, (entered_spine_memoryPotential_lt entered gas z hz).trans_le (by decide +kernel)⟩
  rw [spine_context F.run z hz]
  exact gas

/-- The bytecode and annotation checks together justify every free-pointer read.
Storage bounds are obligations at each node, so a call cannot silently invalidate one. -/
theorem observations {code : ByteArray} {c : Cert} {ann : List Ann}
    {bounds : StorageBounds} {F : Frame.Run.Node} (check : Cert.check code c = true)
    (valid : fpCert c ann bounds = true) (entered : F.start.Entered)
    (gas : F.start.context.block.rules.stateGas = none) (hc : F.start.context.code = code)
    (slots : ∀ z ∈ Frame.Run.spine F.run, StorageOk bounds z.start.context z.start.state) :
    SpineAll FpNodeObs F :=
  fpCert_sound_of_bounds valid (lift_prefix_node check hc entered.pc)
    fun z hz => ⟨nodeOk_of_entered entered gas z hz, slots z hz⟩

end Blanc.Lift.FreePtr

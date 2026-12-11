import Blanc.Uniswap.V4.Usdc.FrameInterface
import Blanc.Lift.Store

/-! # USDC's point-level per-code facts (proposed to WSL)

Two named per-code facts the point-level carry of the proxy's two slots consumes. They are stated
here, locally, with exactly the types proposed to WSL; the master moves them into
`FrameInterface.lean` when WSL agrees.

* (E') `UsdcSlotsUntouched codes I`: on the spine of every frame running implementation `I` in
  USDC's storage, with the proxy's two named slots kept apart from the frame's own, no `SSTORE`
  writes the implementation slot or the admin slot.
* (L) `LibraryNoStore codes`: the library's spine has no `SSTORE`.
-/

namespace Blanc.V4.Usdc

open Jaune Blanc.Lift Blanc.V4.Headline

/-- **(E') Implementation `I` writes neither proxy slot**, at any step of its own spine. -/
def UsdcSlotsUntouched (codes : UsdcCodes) (I : UsdcVersion) : Prop :=
  ∀ fork F, UsdcForkScope fork → UsdcFrame codes I fork F →
    UsdcFrameApart F [(usdcImplSlotName, 0), (usdcAdminSlotName, 0)] →
    ∀ x ∈ Frame.Run.spine F.run, IsSStoreNode x →
      SStoreKey x ≠ usdcImplSlot.toU256 ∧ SStoreKey x ≠ usdcAdminSlot.toU256

/-- **(L) The library stores nothing**: for every frame running the library's code, entered
fresh under a fork in scope, in any storage context, no node of its own spine is an `SSTORE`. -/
def LibraryNoStore (codes : UsdcCodes) : Prop :=
  ∀ fork (F : Frame.Run.Node), UsdcForkScope fork → F.start.context.block.fork = fork →
    F.start.context.code = codes.lib → F.start.Entered → ∀ x ∈ Frame.Run.spine F.run,
      ¬ IsSStoreNode x

end Blanc.V4.Usdc

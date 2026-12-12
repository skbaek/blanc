import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerModifyCall

/-! The position-read witness carried from a liquidity handler's own approval check. -/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerPositionRead

open Jaune Blanc.Chain
open HandlerKit HandlerModifyCall SubscribeWalk

/-- The handler read the key and ticks for `t` at `y`, between its check at `g` and its manager
call at `x`. The read and check have the same world. -/
def PosmCallAtGuard (F g x : Frame.Run.Node) (t liq : U256) (hook cd : Bytes) : Prop :=
  ∃ y, PosmKeyAt F y t ∧ StaticPrefix g y ∧ StaticPrefix y x ∧
    y.start.state.world = g.start.state.world ∧ HandlerFmp.KeyHashed F g.start.state.world t ∧
    cd = posmCall (word F.start.context y.start.state.world) t liq hook

/-- The manager call's bytes at the position-read node. -/
theorem PosmCallAtGuard.read {F g x : Frame.Run.Node} {t liq : U256} {hook cd : Bytes}
    (h : PosmCallAtGuard F g x t liq hook cd) :
    ∃ y, PosmKeyAt F y t ∧ StaticPrefix y x ∧
      cd = posmCall (word F.start.context y.start.state.world) t liq hook := by
  obtain ⟨y, key, _, pre, _, _, bytes⟩ := h
  exact ⟨y, key, pre, bytes⟩

/-- The preimage was hashed by this frame for the record at its own check. -/
theorem PosmCallAtGuard.hashedKey {F g x : Frame.Run.Node} {t liq : U256} {hook cd : Bytes}
    (h : PosmCallAtGuard F g x t liq hook cd) : HandlerFmp.KeyHashed F g.start.state.world t := by
  obtain ⟨_, _, _, _, _, seen, _⟩ := h
  exact seen

/-- The manager call's bytes at the same round's check node. -/
theorem PosmCallAtGuard.atGuard {F g x : Frame.Run.Node} {t liq : U256} {hook cd : Bytes}
    (h : PosmCallAtGuard F g x t liq hook cd) :
    cd = posmCall (word F.start.context g.start.state.world) t liq hook := by
  obtain ⟨_, _, _, _, world, _, bytes⟩ := h
  rw [bytes, world]

end Blanc.Lift.UniswapV4.PositionManager.HandlerPositionRead

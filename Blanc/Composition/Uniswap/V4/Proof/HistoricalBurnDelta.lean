import Blanc.Lift.StaticStepStorage
import Blanc.Composition.Uniswap.V4.Proof.IntegrityRequestPosition
import Blanc.Composition.Uniswap.V4.Proof.RemovesAsAsked

/-! The burn encodes a debit of the whole position. Its own clearing stores are in the
position manager's account and its intervening calls are static, so the liquidity read at
the guard is still current when the manager call starts. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (StaticPrefix)
open Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall (posmCall)
open Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk (word)

/-- The liquidity field does not depend on how much hook data follows the call's header. -/
theorem burnDebit {W : World} {t v : U256} {hook : Bytes} {data : Bytes}
    (amount : v.toNat = Lp.liquidity W t)
    (bytes : data = posmCall (Posm.word W) t (0 - v) hook) :
    Blanc.CL.wrapI 256 (calldataWord data 7) = -(Lp.liquidity W t : Int) := by
  let p := Lp.position W t
  apply liquidityAsked_negated p ⟨Lp.liquidity W t, Lp.liquidity_lt W t⟩
    (p.salt.toBytes ++ wordOf 0x140 ++ Lp.abiBytes hook)
  rw [bytes, posmCall_eq, ← Jaune.toU256_toNat v, zero_sub_toBytes, amount]
  simp only [List.append_assoc]
  rfl

/-- The manager's own liquidity cannot have changed between the read and the call. -/
theorem burnLiquidity_kept {F g x : Frame.Run.Node}
    (recipient : F.start.context.recipient = Posm.addr)
    (loc : Frame.Run.spine g.run <:+ Frame.Run.spine F.run)
    (pre : StaticPrefix g x) (coded : (g.start.state.world.state.get manager).code.size ≠ 0)
    (p : Pos) : positionLiquidity (nodeWorldN x) p = positionLiquidity (nodeWorldN g) p := by
  obtain ⟨front, eq, static⟩ := pre
  have spared : ∀ n ∈ front, IsSStoreNode n → n.start.context.recipient ≠ manager := by
    intro n mem _
    have inF := loc.subset (show n ∈ Frame.Run.spine g.run from eq ▸ List.mem_append_left _ mem)
    rw [spine_context F.run n inF, recipient]
    exact (by decide +kernel : Posm.addr ≠ manager)
  have same := storage_of_static_stretch_of_spared front g x eq spared static coded
  unfold positionLiquidity sload nodeWorldN
  rw [same]

/-- Read the burn handler's exact call as a full debit at its send node. -/
theorem burnLiquidityAsked {F g x : Frame.Run.Node} {s : Spawn} {t v : U256} {hook : Bytes}
    (recipient : F.start.context.recipient = Posm.addr)
    (loc : Frame.Run.spine g.run <:+ Frame.Run.spine F.run)
    (pre : StaticPrefix g x) (installed : g.start.state.world.state.getCode manager = managerCode)
    (amount : v.toNat = Lp.liquidity g.start.state.world t)
    (bytes : s.child.message.context.calldata =
      posmCall (word F.start.context g.start.state.world) t (0 - v) hook) :
    Blanc.CL.wrapI 256 (calldataWord s.child.message.context.calldata 7) =
      -(positionLiquidity (nodeWorldN x) (Lp.position (nodeWorldN g) t) : Int) := by
  have coded : (g.start.state.world.state.get manager).code.size ≠ 0 := by
    change (g.start.state.world.state.getCode manager).size ≠ 0
    rw [installed]
    exact managerCode_size_ne
  rw [burnLiquidity_kept recipient loc pre coded]
  unfold word at bytes
  rw [recipient] at bytes
  exact burnDebit amount bytes

end Blanc.V4.Proof

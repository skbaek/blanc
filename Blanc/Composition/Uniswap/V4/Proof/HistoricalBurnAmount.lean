import Blanc.Composition.Uniswap.V4.Proof.HistoricalBurnWalk
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerBurn

/-! The amount carried to the burn's 0x425f branch is the full liquidity at its own guard. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.V4
open Blanc.Lift.UniswapV4.PositionManager
open HandlerBurn HandlerKit HandlerFmp SubscribeWalk
open Blanc.Lift.UniswapV4.PoolManager (lowMask toNat_and_lowMask)

/-- Read the manager's installed code at the check. The position reader has not changed that
world. The second 128-bit mask before the clearing stores leaves the amount unchanged. -/
theorem burnRead_exact {F : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop}
    (rules : F.start.context.block.rules.stateGas = none) (safe : SendsSafe C)
    (recipient : F.start.context.recipient = Posm.addr)
    (installed : ∀ g ∈ Frame.Run.spine F.run, g.start.state.world.state.getCode manager = managerCode)
    (ordinary : ¬ F.start.context.block.rules.isPrecompile manager) :
    BurnRead F S C (fun w t v => v.toNat = Lp.liquidity w t) := by
  intro g nd ek M t ptr lo info hi ret rest _ pos fmp hs hc hst hm hw
  by_cases returned : ∃ mid v, ek = some mid ∧ mid.start.state.stack = v :: rest ∧
      ((lowMask 128).and v).toNat = Lp.liquidity g.start.state.world t
  · exact .inr returned
  left
  intro loc pre
  have code := installed g (loc.subset (spine_self_mem g))
  have key := pos.key
  rw [pos.lower, pos.upper, pos.record] at hst
  rw [pos.record] at key
  unfold word at hst key
  rw [recipient] at hst key
  refine burnLiquidityReadS (S := S) (g := g) (t := t) rules safe recipient code ordinary
    fmp pos.high key hs hc hst hm hw ?_ loc pre
  intro mid v m same _ stack _ _ amount
  apply False.elim
  refine returned ⟨mid, v, same, stack, ?_⟩
  change (lowMask 128 &&& v).toNat = _
  rw [WordBits.U256.and_comm]
  rw [toNat_and_lowMask _ (by decide), amount]
  change positionLiquidity _ _ % 2 ^ 128 = positionLiquidity _ _
  rw [← burnReadSlot_liquidity, Nat.mod_mod]

end Blanc.V4.Proof

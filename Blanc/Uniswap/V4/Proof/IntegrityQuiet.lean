import Blanc.Uniswap.V4.Proof.IntegrityInterface

/-!
# Quiet entries of the position manager: no lock write, no liquidity action

Goal `blanc-uniswap-line-v1`, WP5 (request isolation), part (b). Every entry of the position
manager but the two request shells (`modifyLiquidities`, `modifyLiquiditiesWithoutUnlock`) and
`unlockCallback` writes no transient word on its own spine and sends the manager neither
`modifyLiquidity` nor `unlock`. Each row of the frame rules proves this for its entries
(`*_quiet`) from the same site facts its frame rules use; `IsolationQuietRows` assembles them.

* `NoTStore F`: no step of the frame's own spine is a `TSTORE`.
* `SendsNoLiquidityAction F`: no call of the frame's own spine sends the manager `modifyLiquidity`
  or `unlock`.
* `PosmQuietOn S`: both, for every frame of the position manager whose entry selector satisfies
  `S`, whatever its exit.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline

/-- **No step of the frame's own spine writes a transient word.** -/
def NoTStore (F : Frame.Run.Node) : Prop :=
  ∀ w ∈ Frame.Run.spine F.run, w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .tstore))

/-- **No call of the frame's own spine sends the manager `modifyLiquidity` or `unlock`.** -/
def SendsNoLiquidityAction (F : Frame.Run.Node) : Prop :=
  ∀ c s, c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
    s.child.message.context.recipient = manager →
      calldataSelector s.child.message.context.calldata ≠ selModifyLiquidity ∧
      calldataSelector s.child.message.context.calldata ≠ selUnlockSent

/-- **A quiet frame of the position manager**: if `F` is a frame of the position manager, it
writes no transient word and sends no liquidity action. -/
def QuietAt (F : Frame.Run.Node) : Prop := PosmFrame F → NoTStore F ∧ SendsNoLiquidityAction F

/-- **The entries whose selector satisfies `S` are quiet**, in every frame whatever its exit. -/
def PosmQuietOn (S : Nat → Prop) : Prop := ∀ F : Frame.Run.Node, S (entrySelector F) → QuietAt F

/-- A frame with no message instruction on its spine sends nothing. -/
theorem sendsNoLiquidityAction_of_noSpawn {F : Frame.Run.Node}
    (noSpawn : ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x ≠ some s) : SendsNoLiquidityAction F :=
  fun c s hc spawn _ => (noSpawn c hc s spawn).elim

/-- A frame whose calls never reach the manager sends no liquidity action. -/
theorem sendsNoLiquidityAction_of_offManager {F : Frame.Run.Node}
    (off : ∀ c s, c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
      s.child.message.context.recipient ≠ manager) : SendsNoLiquidityAction F :=
  fun c s hc spawn toManager => (off c s hc spawn toManager).elim

end Blanc.V4.Proof

import Blanc.Composition.Lift.UniswapV4.PositionManager.ApprovalWalk

/-! # The nonce revocation store is in the nested nonce mapping -/

namespace Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk

open Jaune Blanc.Lift Blanc.Chain
open ApprovalSites

/-- The actual hash inputs and key for a write to a nonce bitmap. -/
def NonceWrite (F w : Frame.Run.Node) : Prop :=
  ∃ holder index : U256,
    holder.toBytes ++ (6 : U256).toBytes ∈
      (Frame.Run.spine F.run).filterMap (fun y => hashedAt? (bare y)) ∧
    index.toBytes ++ (keccakTwoWords holder 6).toBytes ∈
      (Frame.Run.spine F.run).filterMap (fun y => hashedAt? (bare y)) ∧
    SStoreKey w = keccakTwoWords index (keccakTwoWords holder 6)

private theorem nonceBitmap {F w nd : Frame.Run.Node} {ctx : CallContext} {mem : Memory}
    {W : World} {endN : Option Frame.Run.Node} {owner nonce ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_2a54_c154 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = owner :: nonce :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (after : ∀ mid, endN = some mid → SpineSStoreP mid (fun _ => False)) :
    BeforeStore F w (NonceWrite F w) nd endN := by
  dsimp only [t_2a54_c154] at hs
  iterate 21 step_spine
  apply BeforeStore.mappingHash (F := F) (w := w) (P := NonceWrite F w) hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw inner
  iterate 9 step_spine
  apply BeforeStore.mappingHash (F := F) (w := w) (P := NonceWrite F w) hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw outer
  step_spine_all
  apply BeforeStore.atStore (F := F) (w := w) (P := NonceWrite F w) storeFree_checked hs (by decide +kernel) after
  intro atTarget
  subst w
  exact ⟨_, _, inner, outer, by rw [SStoreKey, hst, List.headD_cons, show Bytes.toU256 [6] = (6 : U256) from rfl]⟩

/-- An actual persistent store reached by `revokeNonce` uses the nonce bitmap's two hashes. -/
theorem revokeNonce_body {F w nd : Frame.Run.Node} {ctx : CallContext} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd (body .revokeNonce) none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [ApprovalEntry.revokeNonce.selector])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W) :
    BeforeStore F w (NonceWrite F w) nd none := by
  dsimp only [body, t_0286_c333] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[74]? = some t_063e_c74 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_063e_c74] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_064b_c74] at hs
    repeat step_spine_input
    apply BeforeStore.enterCall (F := F) (w := w) (P := NonceWrite F w)
      (show cert.prog[154]? = some t_2a54_c154 from rfl) hs hc hst hm hw
    intro inner endN hs hc hst hm hw tail
    exact nonceBitmap (F := F) (w := w) hs hc hst hm hw (fun mid he => noStore (tail mid he) (by decide +kernel))
  · intro nx _ hs _ _ _ _
    exact BeforeStore.close storeFree_checked hs (by decide +kernel) (fun _ h => by cases h)

end Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk

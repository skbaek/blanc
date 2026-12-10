import Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk

/-! # The bytes of `setApprovalForAll` hash the actual frame caller -/

namespace Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk

open Jaune Blanc.Lift Blanc.Chain
open ApprovalSites

/-- The actual key and two observed hash inputs of the operator store. -/
def OperatorWrite (F w : Frame.Run.Node) : Prop :=
  ∃ operator : Address,
    F.start.context.caller.toU256.toBytes ++ (5 : U256).toBytes ∈
      (Frame.Run.spine F.run).filterMap (fun y => hashedAt? (bare y)) ∧
    operator.toU256.toBytes ++ (keccakTwoWords F.start.context.caller.toU256 5).toBytes ∈
      (Frame.Run.spine F.run).filterMap (fun y => hashedAt? (bare y)) ∧
    SStoreKey w = keccakTwoWords operator.toU256 (keccakTwoWords F.start.context.caller.toU256 5)

private theorem operatorBitmap {F w nd : Frame.Run.Node} {mem : Memory} {W : World}
    {endN : Option Frame.Run.Node} {operator flag ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_36b8_c174 endN) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = F.start.context.caller.toU256 :: operator :: flag :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (after : ∀ mid, endN = some mid → SpineSStoreP mid (fun _ => False)) :
    BeforeStore F w (OperatorWrite F w) nd endN := by
  dsimp only [t_36b8_c174] at hs
  iterate 22 step_spine
  apply BeforeStore.mappingHash (F := F) (w := w) (P := OperatorWrite F w) hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw inner
  rw [callerMask] at hst inner
  iterate 13 step_spine
  apply BeforeStore.mappingHash (F := F) (w := w) (P := OperatorWrite F w) hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw outer
  rw [stackAddressMask] at hst outer
  step_spine_all
  refine cpsStep_jump (show cert.prog[237]? = some t_370c_c237 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_370c_c237] at hs
  step_spine_all
  apply BeforeStore.atStore (F := F) (w := w) (P := OperatorWrite F w) storeFree_checked hs (by decide +kernel) after
  intro atTarget
  subst w
  exact ⟨operator.toAddress, inner, outer, by rw [SStoreKey, hst, List.headD_cons, show Bytes.toU256 [5] = (5 : U256) from rfl]⟩

/-- Every persistent store reached by `setApprovalForAll` is keyed by the frame caller. -/
theorem setApprovalForAll_body {F w nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunSpine cert nd (body .setApprovalForAll) none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [ApprovalEntry.setApprovalForAll.selector])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W) :
    BeforeStore F w (OperatorWrite F w) nd none := by
  dsimp only [body, t_01ff_c360] at hs
  step_spine_all
  refine cpsStep_jump (show cert.prog[101]? = some t_1a7b_c101 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_1a7b_c101] at hs
  repeat step_spine_input
  apply cpsStep_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_1a81_c101] at hs
    repeat step_spine_input
    apply cpsStep_branch hs hc hst hm hw
    · intro nx _ hs hc hst hm hw
      dsimp only [t_1a8d_c101] at hs
      repeat step_spine_input
      apply BeforeStore.addressCheck (F := F) (w := w) (P := OperatorWrite F w)
        hs hc hst hm hw
      intro nx hs hc hst hm hw
      dsimp only [t_1a98_c101] at hs
      repeat step_spine_input
      apply cpsStep_branch hs hc hst hm hw
      · intro nx _ hs hc hst hm hw
        dsimp only [t_1aa5_c101] at hs
        step_spine_all
        apply BeforeStore.enterCall (F := F) (w := w) (P := OperatorWrite F w)
          (show cert.prog[174]? = some t_36b8_c174 from rfl) hs hc hst hm hw
        intro inner endN hs hc hst hm hw tail
        exact operatorBitmap (F := F) (w := w) hs hc hst hm hw (fun mid he => noStore (tail mid he) (by decide +kernel))
      · intro nx _ hs _ _ _ _
        exact BeforeStore.close storeFree_checked hs (by decide +kernel) (fun _ h => by cases h)
    · intro nx _ hs _ _ _ _
      exact BeforeStore.close storeFree_checked hs (by decide +kernel) (fun _ h => by cases h)
  · intro nx _ hs _ _ _ _
    exact BeforeStore.close storeFree_checked hs (by decide +kernel) (fun _ h => by cases h)

end Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk

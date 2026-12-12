import Blanc.Composition.Lift.UniswapV4.PositionManager.ApprovalWalk

/-! # The owner and operator paths to the deployed `approve` store -/

namespace Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk

open Jaune Blanc.Lift Blanc.Chain
open ApprovalSites

/-- The owner word as read by the actual `approve` guard. -/
def loadedOwner (ctx : CallContext) (W : World) (token : U256) : Address :=
  ((W.state.get ctx.recipient).storage.get (keccakTwoWords token 2)).toAddress

/-- The actual `approve` guard accepts the owner or a nonzero low byte of its operator word. -/
def ApproveAllowed (ctx : CallContext) (W : World) (token : U256) : Prop :=
  ctx.caller = loadedOwner ctx W token ∨
    ((W.state.get ctx.recipient).storage.get
      (keccakTwoWords ctx.caller.toU256 (keccakTwoWords (loadedOwner ctx W token).toU256 5))).and 0xff ≠ 0

/-- The actual approval store hashes its token with mapping base `4`, after its guard passes. The
token is the one the call data names (its second argument word, at byte 36). -/
def ApprovalWrite (F w : Frame.Run.Node) : Prop :=
  ∃ token : U256, token = Bytes.toU256 (F.start.context.calldata.sliceD 36 32 0) ∧ token.toBytes ++ (4 : U256).toBytes ∈
      (Frame.Run.spine F.run).filterMap (fun y => hashedAt? (bare y)) ∧
    SStoreKey w = keccakTwoWords token 4 ∧ ApproveAllowed F.start.context w.start.state.world token

private theorem writeApproved {F w nd : Frame.Run.Node} {mem : Memory} {W : World}
    {endN : Option Frame.Run.Node} {owner approved token ret : U256} {rest : List U256}
    (allowed : ApproveAllowed F.start.context W token)
    (tokArg : token = Bytes.toU256 (F.start.context.calldata.sliceD 36 32 0))
    (hs : SFunc.RunPrefix cert nd t_2ab5_c119 endN) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = owner :: approved :: token :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (after : ∀ mid, endN = some mid → SpineSStoreP mid (fun _ => False)) :
    BeforeStore F w (ApprovalWrite F w) nd endN := by
  dsimp only [t_2ab5_c119] at hs
  iterate 19 step_spine
  apply BeforeStore.mappingHash (F := F) (w := w) (P := ApprovalWrite F w) hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw input
  step_spine_all
  apply BeforeStore.atStore (F := F) (w := w) (P := ApprovalWrite F w) storeFree_checked hs (by decide +kernel) after
  intro atTarget
  subst w
  exact ⟨token, tokArg, input, by rw [SStoreKey, hst, List.headD_cons, show Bytes.toU256 [4] = (4 : U256) from rfl], by rw [hw]; exact allowed⟩

private theorem approvalGate {F w nd : Frame.Run.Node} {mem : Memory} {W : World}
    {condition approved token owner sel : U256} (guard : condition = 0 → ApproveAllowed F.start.context W token)
    (tokArg : token = Bytes.toU256 (F.start.context.calldata.sliceD 36 32 0))
    (hs : SFunc.RunPrefix cert nd t_087a_c11 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [condition, approved, token, owner, sel])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W) :
    BeforeStore F w (ApprovalWrite F w) nd none := by
  dsimp only [t_087a_c11] at hs
  step_spine_all
  apply cpsPre_branch hs hc hst hm hw
  · intro nx zero hs hc hst hm hw
    dsimp only [t_087f_c11] at hs
    step_spine_all
    apply BeforeStore.enterCall (F := F) (w := w) (P := ApprovalWrite F w)
      (show cert.prog[119]? = some t_2ab5_c119 from rfl) hs hc hst hm hw
    intro inner endN hs hc hst hm hw tail
    exact writeApproved (F := F) (w := w) (guard zero) tokArg hs hc hst hm hw (fun mid he => noStore (tail mid he) (by decide +kernel))
  · intro nx _ hs _ _ _ _
    exact BeforeStore.close storeFree_checked hs (by decide +kernel) (fun _ h => by cases h)

private theorem approveOperator {F w nd : Frame.Run.Node} {mem : Memory} {W : World}
    {condition approved token sel : U256}
    (hs : SFunc.RunPrefix cert nd t_08af_c77 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack =
      [condition, approved, token, (loadedOwner F.start.context W token).toU256, sel])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (tokArg : token = Bytes.toU256 (F.start.context.calldata.sliceD 36 32 0)) :
    BeforeStore F w (ApprovalWrite F w) nd none := by
  dsimp only [t_08af_c77] at hs
  iterate 13 step_spine
  apply BeforeStore.mappingHash (F := F) (w := w) (P := ApprovalWrite F w) hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw _
  iterate 13 step_spine
  apply BeforeStore.mappingHash (F := F) (w := w) (P := ApprovalWrite F w) hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw _
  rw [stackAddressMask, toAddress_toU256] at hst
  step_spine_all
  refine cpsPre_jump (show cert.prog[156]? = some t_08d8_c156 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_08d8_c156] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[11]? = some t_087a_c11 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  apply approvalGate (w := w) _ tokArg hs hc hst hm hw
  intro pass
  exact Or.inr (U256.eqCheck_eq_zero_iff.mp pass)

private theorem ownerMask (x : U256) :
    x.and ((Bytes.toU256 [1] <<< (Bytes.toU256 [0xa0]).toNat) - Bytes.toU256 [1]) =
      x.toAddress.toU256 := by
  have eq := stackAddressMask x
  change ((Bytes.toU256 [1] <<< (Bytes.toU256 [0xa0]).toNat) - Bytes.toU256 [1]) &&& x = _ at eq
  rw [WordBits.U256.and_comm] at eq
  exact eq

private theorem approveOwner {F w nd : Frame.Run.Node} {mem : Memory} {W : World}
    {approved sel : U256}
    (hs : SFunc.RunPrefix cert nd t_0856_c77 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [approved, sel]) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : BeforeStore F w (ApprovalWrite F w) nd none := by
  dsimp only [t_0856_c77] at hs
  iterate 16 step_spine_input
  apply BeforeStore.mappingHash (F := F) (w := w) (P := ApprovalWrite F w) hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw _
  step_spine_all
  rw [ownerMask] at hst
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    refine approvalGate (w := w) ?_ ?_ hs hc hst hm hw
    rotate_left
    · rfl
    intro pass
    apply Or.inl
    have h := U256.eqCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp pass)
    simpa only [toAddress_toU256, loadedOwner, show Bytes.toU256 [2] = (2 : U256) from rfl]
      using congrArg U256.toAddress h
  · intro nx _ hs hc hst hm hw
    exact approveOperator (F := F) (w := w) hs hc hst hm hw rfl

/-- A reached `approve` store targets the approval mapping for the guarded token. -/
theorem approve_body {F w nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd (body .approve) none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [ApprovalEntry.approve.selector])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W) :
    BeforeStore F w (ApprovalWrite F w) nd none := by
  dsimp only [body, t_0277_c336] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[77]? = some t_0839_c77 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_0839_c77] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_083f_c77] at hs
    repeat step_spine_input
    apply cpsPre_branch hs hc hst hm hw
    · intro nx _ hs hc hst hm hw
      dsimp only [t_084b_c77] at hs
      repeat step_spine_input
      apply BeforeStore.addressCheck (F := F) (w := w) (P := ApprovalWrite F w)
        hs hc hst hm hw
      exact fun nx hs hc hst hm hw => approveOwner (F := F) (w := w) hs hc hst hm hw
    · intro nx _ hs _ _ _ _
      exact BeforeStore.close storeFree_checked hs (by decide +kernel) (fun _ h => by cases h)
  · intro nx _ hs _ _ _ _
    exact BeforeStore.close storeFree_checked hs (by decide +kernel) (fun _ h => by cases h)

end Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk

import Blanc.Lift.UniswapV4.PoolManager.ClaimPermissionDispatch
import Blanc.Uniswap.V4.Proof.SegmentClaimPermissionTransient
import Blanc.Uniswap.V4.Proof.ClaimPermissionAccounting
import Blanc.Chain.ScanFramesFacts
import Blanc.Lift.UniswapV4.PoolManager.SwapStoreOrigin

/-! Typed persistent storage attribution and transient preservation for manager permissions. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

/-- The two selectors that only change permissions to spend the manager's ERC-6909 claims. -/
def ClaimPermissionSelector (n : Nat) : Prop := n = 0x426a8493 ∨ n = 0x558a7297

instance (n : Nat) : Decidable (ClaimPermissionSelector n) :=
  inferInstanceAs (Decidable (n = 0x426a8493 ∨ n = 0x558a7297))

/-- Word preservation and the typed provenance of every store in an ERC-6909 permission segment. -/
structure ClaimPermissionSegment (F : Frame.Run.Node) (prev : Option Frame.Run.Node)
    (n m : Frame.Run.Node) (S : List Bytes) : Prop where
  entry : prev = none ∧ n = F
  noSpawn : nodeSpawn m = none
  transient : (nodeWorldN m).transientStorage = (nodeWorldN n).transientStorage
  stores : ∀ w ∈ segNodes n m, IsSStoreNode w →
    ClaimPermissionSlot (S ++ segPreN n m) (SStoreKey w).toNat
  persistent : ∀ k < 2 ^ 256, ¬ ClaimPermissionSlot (S ++ segPreN n m) k →
    sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k

private theorem permission_segment_entry {F n : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (noCall : ∀ w ∈ Frame.Run.spine F.run, IsCallNode w = false)
    (start : SegStartDone F prev n) : prev = none ∧ n = F := by
  rcases start with entry | ⟨w, _, mem, call, _⟩ | ⟨_, mem, call⟩
  · exact entry
  · have absent := noCall w mem
    unfold IsRanCall at call
    unfold IsCallNode at absent
    cases h : w.head <;> simp only [h, Bool.false_eq_true, Frame.Run.Head.spawned?,
      Option.isSome_some, Bool.true_eq_false] at call absent
  · have absent := noCall n mem
    unfold IsDoneCall at call
    unfold IsCallNode at absent
    cases h : n.head <;> simp only [h, Bool.false_eq_true, Frame.Run.Head.spawned?,
      Option.isSome_some, Bool.true_eq_false] at call absent

private theorem permission_segNodes_full {F m : Frame.Run.Node}
    (hm : m ∈ Frame.Run.spine F.run) (finished : IsFinishNode m = true) :
    segNodes F m = Frame.Run.spine F.run := by
  have hlast : m.parentNext = none := by
    rcases m with ⟨r, out, run⟩
    cases run <;> first | rfl | cases finished
  unfold segNodes
  rw [spine_of_parentNext_none hlast, List.length_singleton]
  apply List.take_of_length_le
  have positive := List.length_pos_of_mem hm
  omega

private theorem permission_segment_of_spine {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S parents : List Bytes} {final : Bytes}
    (hist : SpineHist (permissionWriteOb parents final) [] F)
    (typed : ∀ T, (∀ p ∈ final :: parents, p ∈ T) → ClaimPermissionSlot T (hashSlot final 0))
    (start : SegStartDone F prev n) (finish : SegEndN n m)
    (code : ((nodeWorldN n).state.get manager).code.size ≠ 0) :
    ClaimPermissionSegment F prev n m S := by
  have safe (w : Frame.Run.Node) (hw : w ∈ Frame.Run.spine F.run) :
      IsCallNode w = false ∧ ¬ IsTStoreNode w := by
    obtain ⟨_, _, atNode⟩ := hist.mem hw
    exact ⟨Bool.eq_false_iff.mpr atNode.2.2.1, atNode.2.1⟩
  obtain ⟨hprev, hn⟩ := permission_segment_entry (fun w hw => (safe w hw).1) start
  subst prev n
  have noCall := (safe m finish.1).1
  have noSpawn : nodeSpawn m = none := by
    unfold nodeSpawn spawnOf bare
    unfold IsCallNode at noCall
    cases h : m.head <;> first | rfl | (rw [h] at noCall; cases noCall)
  have isFinish := finish.2.1
  rw [noCall, Bool.false_or] at isFinish
  have full := permission_segNodes_full finish.1 isFinish
  obtain ⟨_, _, atFinish⟩ := hist.mem finish.1
  have present : ClaimPermissionSlot (S ++ segPreN F m) (hashSlot final 0) := by
    apply typed
    intro p hp
    have seen := atFinish.2.2.2 isFinish p hp
    rw [List.nil_append] at seen
    obtain ⟨w, hw, hpw⟩ := List.mem_filterMap.mp seen
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨w, ?_, hpw⟩)
    rw [full]
    exact List.mem_of_mem_take hw
  have allStores : ∀ w ∈ segNodes F m, IsSStoreNode w →
      ClaimPermissionSlot (S ++ segPreN F m) (SStoreKey w).toNat := by
    intro w hw store
    rw [full] at hw
    obtain ⟨_, _, atStore⟩ := hist.mem hw
    exact (atStore.1 store).1.symm ▸ present
  refine ⟨⟨rfl, rfl⟩, noSpawn, permission_spine_transient safe finish.1, allStores, ?_⟩
  intro k hk outside
  exact segment_sload_eq_of_sstore_ne finish hk code fun w hw _ store keyEq =>
    outside (keyEq ▸ allStores w hw store)

/-- The actual successful permission frame has one segment. Its stores have typed provenance in
that segment's recorded hash inputs, and both transient storage and other persistent words keep
their values. -/
theorem claimPermission_segment_frame {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (selector : ClaimPermissionSelector (calldataSelector F.start.context.calldata))
    (start : SegStartDone F prev n) (finish : SegEndN n m)
    (code : ((nodeWorldN n).state.get manager).code.size ≠ 0) :
    ClaimPermissionSegment F prev n m S := by
  obtain ⟨ex, hex⟩ := rawFinished_ok finished
  have stops : Stops ex := by
    rw [hex] at finished
    cases ex <;> trivial
  let ctx := F.start.context
  rcases selector with approve | operator
  · refine permission_segment_of_spine (approve_permission_spine frame.code frame.entered hex stops approve)
      (fun T preimages => ?_) start finish code
    exact .allowance ctx.caller (permissionSpender ctx) (approveIdWord ctx)
      (preimages _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (preimages _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (preimages _ List.mem_cons_self)
  · refine permission_segment_of_spine (operator_permission_spine frame.code frame.entered hex stops operator)
      (fun T preimages => ?_) start finish code
    exact .operator ctx.caller (permissionSpender ctx).toU256
      (preimages _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (preimages _ List.mem_cons_self)

/-- Both deployed ERC-6909 permission selectors satisfy the completed segment accounting rule. -/
theorem segmentRulesAt_claimPermission {F : Frame.Run.Node}
    (selector : ClaimPermissionSelector (calldataSelector F.start.context.calldata)) :
    SegmentRulesAt F := by
  intro S prev n m G frame finished _ _ start finish _ _ code apart fresh parse related
  have writes := claimPermission_segment_frame (S := S) frame finished selector start finish code
  refine claimPermission_segment writes.persistent (fun k => ?_) ?_ writes.noSpawn apart fresh parse related
  · unfold tload
    rw [writes.transient]
  · rw [writes.entry.1]
    rfl

end Blanc.V4.Proof

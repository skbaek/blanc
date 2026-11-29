import Blanc.Lift.UniswapV4.PoolManager.ClaimTransferSpine
import Blanc.Uniswap.V4.Proof.SegmentClaimPermissionTransient
import Blanc.Lift.UniswapV4.PoolManager.SwapStoreOrigin
import Blanc.Uniswap.V4.Proof.SegmentStart
import Blanc.Uniswap.V4.Proof.GrowthFrameClaims

/-! Completed segment accounting for deployed ERC-6909 `transfer` (`0x095bcdb6`) and
`transferFrom` (`0xfe99049a`) frames. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

private theorem haltRun_return_world {ctx : CallContext} {s st : Frame.State} {out : Bytes}
    (h : HaltOp.step ctx s .return_ = .ok (.finished out st)) : st.world = s.world := by
  simp only [HaltOp.step, Frame.Exit.catchHalt, bind, Except.bind, Frame.State.popToNat,
    Frame.State.liftMachineValue, Frame.State.chargeGas, Frame.State.liftMachine,
    Frame.State.withMachine, pure, Except.pure] at h
  cases h1 : s.machine.popToNat <;> simp only [h1, Except.ok.injEq, reduceCtorEq] at h
  rename_i p1
  cases h2 : p1.2.popToNat <;> simp only [h2, Except.ok.injEq, reduceCtorEq] at h
  rename_i p2
  cases h3 : Machine.chargeGas (Frame.State.memoryExpansionCost
      { machine := p2.2, world := s.world, substate := s.substate, trail := s.trail }
      [(p1.1, p2.1)]) p2.2 <;> simp only [h3, Except.ok.injEq, reduceCtorEq] at h
  simp only [Frame.Exit.finished.injEq] at h
  obtain ⟨_, rfl⟩ := h
  rfl

private theorem claimTransfer_finish_world {F m : Frame.Run.Node} {out : Bytes} {st : Frame.State}
    (raw : F.exit = .ok (.finished out st)) (member : m ∈ Frame.Run.spine F.run)
    (ret : m.start.getOp = some (.halt .return_)) : nodeWorldN m = st.world := by
  obtain ⟨_, same, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F m).mpr member
  have hex := same.trans raw
  rcases m with ⟨r, exit, run⟩
  dsimp only at hex ret
  subst exit
  have step := step_of_halt (l := .return_) ret
  have finish := (run_of_halt run step).1
  exact (haltRun_return_world finish).symm

private theorem claimTransfer_preimages_in_seg {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {sender recipient : Address} {id : U256} {extra : List Bytes → Prop}
    (hist : SpineHist (claimTransferOb sender recipient id extra) [] F)
    (mono : ∀ {A B : List Bytes}, (∀ x ∈ A, x ∈ B) → extra A → extra B)
    (start : SegStartDone F prev n) (finish : SegEndN n m) :
    prev = none ∧ n = F ∧ nodeSpawn m = none ∧
      m.start.getOp = some (.halt .return_) ∧
      claimInnerPre sender ∈ S ++ segPreN F m ∧
      claimInnerPre recipient ∈ S ++ segPreN F m ∧
      claimWordPre sender id ∈ S ++ segPreN F m ∧
      claimWordPre recipient id ∈ S ++ segPreN F m ∧
      extra (S ++ segPreN F m) ∧
      (∀ w ∈ segNodes F m, IsSStoreNode w →
        (SStoreKey w).toNat = hashSlot (claimWordPre sender id) 0 ∨
        (SStoreKey w).toNat = hashSlot (claimWordPre recipient id) 0 ∨
        ClaimPermissionSlot (S ++ segPreN F m) (SStoreKey w).toNat) ∧
      (∀ k, tload manager (nodeWorldN m) k = tload manager (nodeWorldN F) k) := by
  have safe (w : Frame.Run.Node) (hw : w ∈ Frame.Run.spine F.run) :
      IsCallNode w = false ∧ ¬ IsTStoreNode w := by
    obtain ⟨_, _, atNode⟩ := hist.mem hw
    exact ⟨Bool.eq_false_iff.mpr atNode.2.2.1, atNode.2.1⟩
  have entryPair : prev = none ∧ n = F :=
    segStartDone_of_no_call (fun w hw => (safe w hw).1) start
  obtain ⟨rfl, rfl⟩ := entryPair
  have noCall := (safe m finish.1).1
  have noSpawn : nodeSpawn m = none := by
    unfold nodeSpawn spawnOf bare
    unfold IsCallNode at noCall
    cases hh : m.head <;> first | rfl | (rw [hh] at noCall; cases noCall)
  have isFinish := finish.2.1
  rw [noCall, Bool.false_or] at isFinish
  have full : segNodes n m = Frame.Run.spine n.run := by
    have hlast : m.parentNext = none := by
      rcases m with ⟨r, out, run⟩
      cases run <;> first | rfl | cases isFinish
    unfold segNodes
    rw [spine_of_parentNext_none hlast, List.length_singleton]
    apply List.take_of_length_le
    have positive := List.length_pos_of_mem finish.1
    omega
  obtain ⟨j, hj, atFinish⟩ := hist.mem finish.1
  obtain ⟨hop, hsi, hri, hso, hro, hextra⟩ := atFinish.2.2.2 isFinish
  rw [List.nil_append] at hsi hri hso hro hextra
  have subPrefix : ∀ p ∈ ((Frame.Run.spine n.run).take j).filterMap (fun w => hashedAt? (bare w)),
      p ∈ S ++ segPreN n m := by
    intro p hp
    obtain ⟨w, hw, hpw⟩ := List.mem_filterMap.mp hp
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨w, ?_, hpw⟩)
    rw [full]
    exact List.mem_of_mem_take hw
  have transEq : ∀ k, tload manager (nodeWorldN m) k = tload manager (nodeWorldN n) k := by
    intro k
    unfold tload nodeWorldN
    rw [permission_spine_transient safe finish.1]
  refine ⟨rfl, rfl, noSpawn, hop, subPrefix _ hsi, subPrefix _ hri,
    subPrefix _ hso, subPrefix _ hro, mono subPrefix hextra, fun w hw hss => ?_, transEq⟩
  rw [full] at hw
  obtain ⟨j', hj', atStore⟩ := hist.mem hw
  rw [List.nil_append] at atStore
  rcases atStore.1 hss with hs | hr | hp
  · exact Or.inl hs
  · exact Or.inr (Or.inl hr)
  · refine Or.inr (Or.inr (hp.mono fun p hp' => ?_))
    obtain ⟨w', hw', hpw'⟩ := List.mem_filterMap.mp hp'
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨w', ?_, hpw'⟩)
    rw [full]
    exact List.mem_of_mem_take hw'

private theorem sload_eq_claimStored {ctx : CallContext} (hMgr : ctx.recipient = manager)
    (w : World) (key : U256) (k : Nat) (hk : key.toNat = k) :
    sload manager w k = (claimStored ctx w key).toNat := by
  unfold sload claimStored
  rw [hMgr, ← hk, toU256_toNat]

private theorem claimTransfer_other {F m : Frame.Run.Node} {S : List Bytes}
    {sender recipient : Address} {id : U256}
    (finish : SegEndN F m) (code : ((nodeWorldN F).state.get manager).code.size ≠ 0)
    (stores : ∀ w ∈ segNodes F m, IsSStoreNode w →
      (SStoreKey w).toNat = hashSlot (claimWordPre sender id) 0 ∨
      (SStoreKey w).toNat = hashSlot (claimWordPre recipient id) 0 ∨
      ClaimPermissionSlot (S ++ segPreN F m) (SStoreKey w).toNat) :
    ∀ k < 2 ^ 256, k ≠ hashSlot (claimWordPre sender id) 0 →
      k ≠ hashSlot (claimWordPre recipient id) 0 → ¬ ClaimPermissionSlot (S ++ segPreN F m) k →
      sload manager (nodeWorldN m) k = sload manager (nodeWorldN F) k := by
  intro k hk nes ner nop
  refine segment_sload_eq_of_sstore_ne finish hk code fun w hw _ hss heq => ?_
  rcases stores w hw hss with hs | hr | hp
  · exact nes (heq ▸ hs)
  · exact ner (heq ▸ hr)
  · exact nop (heq ▸ hp)

/-- Both deployed ERC-6909 claim transfer selectors (`transfer` at `0x095bcdb6` and `transferFrom`
at `0xfe99049a`) satisfy the completed segment accounting rule. -/
theorem segmentRulesAt_claimTransfer {F : Frame.Run.Node}
    (selector : calldataSelector F.start.context.calldata = 0x095bcdb6 ∨
      calldataSelector F.start.context.calldata = 0xfe99049a) :
    SegmentRulesAt F := by
  intro S prev n m G frame finished _ size start finish _ _ _ _ _ code apart fresh parse related
  obtain ⟨ex, hex⟩ := rawFinished_ok finished
  have rawEx := hex
  rw [hex] at finished
  cases ex with
  | finished out st =>
    have stops : Stops (.finished out st) := trivial
    have hMgr : F.start.context.recipient = manager := beq_iff_eq.mp frame.runsAs
    rcases selector with selTransfer | selTransferFrom
    · have hist := transfer_frame_spine frame.code frame.entered rawEx stops selTransfer
      obtain ⟨rfl, rfl, noSpawn, hop, hsi, hri, hso, hro, -, stores, transEq⟩ :=
        claimTransfer_preimages_in_seg hist (fun _ _ => trivial) start finish
      have worldEq := claimTransfer_finish_world rawEx finish.1 hop
      have mv := transfer_outcome frame rawEx size selTransfer
      rw [← worldEq] at mv
      let recipient := (UniswapV4.PoolManager.calldataWord n.start.context.calldata 4).toAddress
      let id := UniswapV4.PoolManager.calldataWord n.start.context.calldata 0x24
      have combined :
          sload manager (nodeWorldN m) (hashSlot (claimWordPre n.start.context.caller id) 0) +
          sload manager (nodeWorldN m) (hashSlot (claimWordPre recipient id) 0) =
          sload manager (nodeWorldN n) (hashSlot (claimWordPre n.start.context.caller id) 0) +
          sload manager (nodeWorldN n) (hashSlot (claimWordPre recipient id) 0) := by
        rw [sload_eq_claimStored hMgr _ _ _ (claimKey_toNat _ _),
          sload_eq_claimStored hMgr _ _ _ (claimKey_toNat _ _),
          sload_eq_claimStored hMgr _ _ _ (claimKey_toNat _ _),
          sload_eq_claimStored hMgr _ _ _ (claimKey_toNat _ _)]
        exact mv.combined
      have effect : ClaimTransferWorldEffect (S ++ segPreN n m) n.start.context.caller
          recipient id (nodeWorldN n) (nodeWorldN m) :=
        ⟨hsi, hri, hso, hro, combined, claimTransfer_other finish code stores, transEq⟩
      exact effect.segment rfl noSpawn apart fresh parse related
    · have hist := transferFrom_frame_spine frame.code frame.entered rawEx stops selTransferFrom
      obtain ⟨rfl, rfl, noSpawn, hop, hsi, hri, hso, hro, hextra, stores, transEq⟩ :=
        claimTransfer_preimages_in_seg hist (fun hsub h => fun ns noOp nm => (h ns noOp nm).mono hsub)
          start finish
      have worldEq := claimTransfer_finish_world rawEx finish.1 hop
      have eff := transferFrom_outcome frame rawEx size selTransferFrom
      rw [← worldEq] at eff
      let ctx := n.start.context
      let sender := (UniswapV4.PoolManager.calldataWord ctx.calldata 4).toAddress
      let recipient := (UniswapV4.PoolManager.calldataWord ctx.calldata 0x24).toAddress
      let id := UniswapV4.PoolManager.calldataWord ctx.calldata 0x44
      have combined :
          sload manager (nodeWorldN m) (hashSlot (claimWordPre sender id) 0) +
          sload manager (nodeWorldN m) (hashSlot (claimWordPre recipient id) 0) =
          sload manager (nodeWorldN n) (hashSlot (claimWordPre sender id) 0) +
          sload manager (nodeWorldN n) (hashSlot (claimWordPre recipient id) 0) := by
        rw [sload_eq_claimStored hMgr _ _ _ (claimKey_toNat _ _),
          sload_eq_claimStored hMgr _ _ _ (claimKey_toNat _ _),
          sload_eq_claimStored hMgr _ _ _ (claimKey_toNat _ _),
          sload_eq_claimStored hMgr _ _ _ (claimKey_toNat _ _)]
        cases eff with
        | direct mv => exact mv.combined
        | withAllow wMid val notSelf notOp notMax allow mv =>
          have perm := hextra notSelf notOp notMax
          have neS : claimAllowKey sender.toU256 ctx.caller.toU256 id ≠
              claimKey sender.toU256 id := by
            intro eq
            apply ClaimPermissionSlot.not_claimWord apart hsi hso (by decide : 0 < 8)
            rw [← claimKey_toNat, ← eq]
            exact perm
          have neR : claimAllowKey sender.toU256 ctx.caller.toU256 id ≠
              claimKey recipient.toU256 id := by
            intro eq
            apply ClaimPermissionSlot.not_claimWord apart hri hro (by decide : 0 < 8)
            rw [← claimKey_toNat, ← eq]
            exact perm
          rw [mv.combined, allow.other _ (Ne.symm neS), allow.other _ (Ne.symm neR)]
      have effect : ClaimTransferWorldEffect (S ++ segPreN n m) sender recipient id
          (nodeWorldN n) (nodeWorldN m) :=
        ⟨hsi, hri, hso, hro, combined, claimTransfer_other finish code stores, transEq⟩
      exact effect.segment rfl noSpawn apart fresh parse related
  | reverted _ _ => cases finished
  | halted => cases finished

/-- Transfers of ERC-6909 claims write the two claim balances and permission words only, so
they keep the fee growth inside every listed range. -/
theorem growthFrameAt_claimTransfer {F : Frame.Run.Node}
    (selector : calldataSelector F.start.context.calldata = 0x095bcdb6 ∨
      calldataSelector F.start.context.calldata = 0xfe99049a) : GrowthFrameAt F :=
  growthFrameAt_of_words fun S prev n m frame finished _ start finish code apart => by
    obtain ⟨ex, hex⟩ := rawFinished_ok finished
    have rawEx := hex
    rw [hex] at finished
    cases ex with
    | finished out st =>
      have stops : Stops (.finished out st) := trivial
      rcases selector with selTransfer | selTransferFrom
      · have hist := transfer_frame_spine frame.code frame.entered rawEx stops selTransfer
        obtain ⟨rfl, rfl, _, _, hsi, hri, hso, hro, -, stores, _⟩ :=
          claimTransfer_preimages_in_seg (S := S) hist (fun _ _ => trivial) start finish
        exact .of_claims apart hsi hri hso hro (claimTransfer_other finish code stores)
      · have hist := transferFrom_frame_spine frame.code frame.entered rawEx stops selTransferFrom
        obtain ⟨rfl, rfl, _, _, hsi, hri, hso, hro, _, stores, _⟩ :=
          claimTransfer_preimages_in_seg (S := S) hist (fun hsub h => fun ns noOp nm => (h ns noOp nm).mono hsub)
            start finish
        exact .of_claims apart hsi hri hso hro (claimTransfer_other finish code stores)
    | reverted _ _ => cases finished
    | halted => cases finished

end Blanc.V4.Proof

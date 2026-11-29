import Blanc.Uniswap.V4.Proof.GrowthFrameWords
import Blanc.Uniswap.V4.Proof.SegmentGetterGroup
import Blanc.Uniswap.V4.Proof.SegmentClearDeployed
import Blanc.Uniswap.V4.Proof.SegmentConfig
import Blanc.Uniswap.V4.Proof.SegmentClaimPermission
import Blanc.Uniswap.V4.Proof.SegmentSyncToken
import Blanc.Uniswap.V4.Proof.SegmentSettleCredit
import Blanc.Uniswap.V4.Proof.SegmentTake

/-! The growth frame for the selectors that write no pool word: the readers, `clear`, the two
plain configuration setters, the ERC-6909 permissions, `sync`, both settlements and `take`. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- The checked readers write nothing. -/
theorem growthFrameAt_getter {F : Frame.Run.Node}
    (selector : GetterSelector (calldataSelector F.start.context.calldata)) : GrowthFrameAt F :=
  growthFrameAt_of_words fun _ _ _ _ frame finished _ start finish code _ =>
    .of_sload (getterSegment_words selector frame finished start finish code).2.1.1

/-- `clear` writes transient words only. -/
theorem growthFrameAt_clear {F : Frame.Run.Node}
    (selector : managerSelectorWord F.start.context = Nat.toU256 0x80f0b44c) : GrowthFrameAt F :=
  growthFrameAt_of_words fun _ _ _ _ frame finished sized start finish _ apart =>
    .of_sload (clearSegment_words frame finished sized selector start finish apart).2.2.2.2.persistent

/-- A configuration setter writes one plain slot. -/
theorem growthFrameAt_config (method : ConfigMethod) {F : Frame.Run.Node}
    (selector : managerSelectorWord F.start.context = method.selector) : GrowthFrameAt F :=
  growthFrameAt_of_words fun _ _ _ _ frame finished sized start finish _ apart =>
    .of_plain apart (configSegment_words method selector frame finished sized start finish).2.2.1

/-- The ERC-6909 permission setters write permission words only. -/
theorem growthFrameAt_claimPermission {F : Frame.Run.Node}
    (selector : ClaimPermissionSelector (calldataSelector F.start.context.calldata)) : GrowthFrameAt F :=
  growthFrameAt_of_words fun S _ _ _ frame finished _ start finish code apart =>
    .of_permission apart (claimPermission_segment_frame (S := S) frame finished selector start finish code).persistent

/-- `sync` writes the two saved transient words only, on either side of its balance query. -/
theorem growthFrameAt_sync {F : Frame.Run.Node}
    (sel : managerSelectorWord F.start.context = Nat.toU256 0xa5841194) : GrowthFrameAt F :=
  growthFrameAt_of_words fun _ prev n m frame finished sized start finish code _ => by
    apply RangeWordsKept.of_sload
    rcases manager_sync_path frame finished sized sel with ⟨stop, run, pre, store⟩ |
        ⟨nz, clean, call, pre, run, cx, stack, mem, world⟩
    · obtain ⟨rfl, same, last, _⟩ := sync_stop_segment run pre start finish
      subst n
      subst m
      exact fun k => congrArg (fun s : State => ((s.get manager).storage.get k.toU256).toNat) store.state
    · obtain ⟨site, resumed, mid, stop, bal, sp, w, first, siteWorld, query, tail, halt, currency, reserve⟩ :=
        sync_query_path frame finished nz clean pre run cx stack mem world
      have callFlag := (callNode_resumed_kind query.spawn query.next).1
      rcases single_call_segments frame first callFlag query.next (query.tail.trans tail) halt start finish code with
        ⟨rfl, hn, hm⟩ | ⟨rfl, hm, kept⟩
      · subst n
        subst m
        intro k
        change sload manager site.start.state.world k = sload manager F.start.state.world k
        rw [siteWorld]
      · subst m
        have preserved : WordsEq (nodeWorldN n) (nodeWorldN mid) := by
          change WordsEq _ mid.start.state.world
          rw [query.world]
          exact kept
        intro k
        have eq := congrArg (fun s : State => ((s.get manager).storage.get k.toU256).toNat)
          (reserve.state.trans currency.state)
        exact eq.trans (preserved.1 k)

/-- Both settlements write transient words only, on either side of the balance query. -/
theorem growthFrameAt_settlement {F : Frame.Run.Node}
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x11da60b4 ∨
      managerSelectorWord F.start.context = Nat.toU256 0x3dd45adb) : GrowthFrameAt F :=
  growthFrameAt_of_words fun _ prev n m frame finished sized start finish code apart => by
    apply RangeWordsKept.of_sload
    cases flag : IsCallNode m with
    | true =>
      obtain ⟨_, post, fin, paid, run, abi, _, _, funding⟩ := manager_settle_funding frame finished sized entry
      obtain ⟨last, tail, halt⟩ := settle_posting_terminal run abi
      have different : m ≠ last := fun eq => by
        rw [eq, (terminal_node_facts halt).2.1] at flag
        cases flag
      rcases funding with ⟨_, _, path, _⟩ | ⟨_, _, site, resumed, mid, bal, sp, path, world, query, clear, _⟩
      · exact (different (quiet_terminal_segment halt (path.trans tail) start finish).2.2.1).elim
      · rcases single_call_segments frame path (callNode_resumed_kind query.spawn query.next).1 query.next
            ((query.tail.trans clear).trans tail) halt start finish code with ⟨rfl, hn, hm⟩ | ⟨_, he, _⟩
        · subst n
          subst m
          intro k
          change sload manager site.start.state.world k = sload manager F.start.state.world k
          rw [world]
        · exact (different he).elim
    | false =>
      obtain ⟨_, before, effect⟩ := settlement_terminal_posting frame finished sized entry start finish flag code apart
      intro k
      have after : sload manager (nodeWorldN m) k = sload manager before k := by
        unfold sload
        rw [effect.posted.state]
      exact after.trans (effect.funding.persistent k)

/-- `take` posts a transient debit before its transfer and writes nothing after it. -/
theorem growthFrameAt_take {F : Frame.Run.Node}
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x0b0d9c09) : GrowthFrameAt F :=
  growthFrameAt_of_words fun S prev n m frame fin sized start finish code apart => by
    obtain ⟨out, sf, raw⟩ := rawFinished_form fin
    obtain ⟨site, resumed, path, next, tail⟩ := manager_take_call_path frame raw sized entry
    obtain ⟨transfer, ⟨physical, mem, call, world, sp, spawn, kind, _, _, native, token⟩, written, accounting⟩ :=
      manager_take_posting frame raw sized entry
    have same := transfer_only_call path next tail mem call
    subst physical
    rcases segStartDone_of_one_call (fun _ inFrame called => transfer_only_call path next tail inFrame called)
      start with ⟨rfl, rfl⟩ | ⟨rfl, _, after⟩ | ⟨rfl, rfl, done⟩
    · have endSite : m = site := by
        by_contra ne
        rcases finish.2.2.2 site mem (path.boundary finish.1 finish.2.1) (Ne.symm ne) with quiet | ⟨eq, _⟩
        · rw [call, Bool.true_or] at quiet
          cases quiet
        · rw [eq, managerFrame_entry_not_call frame] at call
          cases call
      subst m
      let tok := Bytes.toU256 (n.start.context.calldata.sliceD 4 32 0)
      let amt := Bytes.toU256 (n.start.context.calldata.sliceD 68 32 0)
      obtain ⟨_, _, _, clean, _, _⟩ := manager_take_debit frame fin sized entry
      have canonical : tok.toAddress.toU256 = tok := u256_toAddress_of_and_mask160 clean
      have member (nz : 0 - amt ≠ 0) : deltaPre n.start.context.caller tok.toAddress ∈ S ++ segPreN n site :=
        List.mem_append_right _ (written site mem (by rw [call, Bool.true_or]) nz)
      have distinct (nz : 0 - amt ≠ 0) : deltaSlotU256 n.start.context.caller.toU256 tok ≠ countSlotU256 := by
        intro eq
        rw [← canonical, deltaSlotU256_eq, countSlotU256_eq] at eq
        have slots := congrArg U256.toNat eq
        rw [U256.toNat_toU256_of_lt (hashSlot_lt _ _),
          U256.toNat_toU256_of_lt (by unfold countSlot stringSlot; exact Nat.mod_lt _ (by decide))] at slots
        exact clear_delta_ne_const apart (member nz) (mem_constantPres_of_name "NonzeroDeltaCount" (by decide)) slots
      have step := accounting distinct
      apply RangeWordsKept.of_sload
      intro k
      unfold sload nodeWorldN
      rw [world, step.state]
    · exact .of_resumed next (fun w hw => (tail w hw).1) (Or.inr (Option.some.inj (after.symm.trans next))) finish code
    · exact .of_resumed next (fun w hw => (tail w hw).1) (Or.inl ⟨rfl, call⟩) finish code

end Blanc.V4.Proof

import Blanc.Lift.UniswapV4.PoolManager.ClaimMintBurnSpine
import Blanc.Uniswap.V4.Proof.ClaimMintBurnBook
import Blanc.Uniswap.V4.Proof.SegmentConfig
import Blanc.Uniswap.V4.Proof.SegmentClaimPermission
import Blanc.Uniswap.V4.Proof.SegmentStart
import Blanc.Uniswap.V4.Proof.GrowthFrameClaims

/-! Segment accounting for the two ERC-6909 claim creation and redemption selectors. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

private theorem observedClaimInputs {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {caller owner cur : Address} {amount : U256} {extra : List Bytes → Prop}
    {out : Bytes} {st : Frame.State} (raw : F.exit = .ok (.finished out st))
    (hist : SpineHist (claimMintBurnOb caller owner cur amount extra) [] F)
    (mono : ∀ {A B : List Bytes}, (∀ x ∈ A, x ∈ B) → extra A → extra B)
    (start : SegStartDone F prev n) (finish : SegEndN n m) :
    prev = none ∧ n = F ∧ nodeWorldN m = st.world ∧ nodeSpawn m = none ∧
    claimInnerPre owner ∈ S ++ segPreN F m ∧ claimOuterPre owner cur ∈ S ++ segPreN F m ∧
    (amount ≠ 0 → deltaPre caller cur ∈ S ++ segPreN F m) ∧ extra (S ++ segPreN F m) := by
  have noCall w (hw : w ∈ Frame.Run.spine F.run) : IsCallNode w = false := by
    obtain ⟨_, _, observation⟩ := hist.mem hw
    exact Bool.eq_false_iff.mpr observation.2.2.1
  obtain ⟨hp, hn⟩ := segStartDone_of_no_call noCall start
  subst prev n
  have done := finish.2.1
  rw [noCall m finish.1, Bool.false_or] at done
  obtain ⟨j, _, observation⟩ := hist.mem finish.1
  obtain ⟨stop, inner, outer, delta, hx⟩ := observation.2.2.2 done
  obtain ⟨world, noSpawn⟩ := config_finishing_node raw finish.1 stop
  rw [List.nil_append] at inner outer delta hx
  have extend (x) (mem : x ∈ ((Frame.Run.spine F.run).take j).filterMap (fun w => hashedAt? (bare w))) :
      x ∈ S ++ segPreN F m := by
    obtain ⟨w, member, hashes⟩ := List.mem_filterMap.mp mem
    apply List.mem_append_right
    refine List.mem_filterMap.mpr ⟨w, ?_, hashes⟩
    rw [permission_segNodes_full finish.1 done]
    exact List.mem_of_mem_take member
  exact ⟨rfl, rfl, world, noSpawn, extend _ inner, extend _ outer, fun hz => extend _ (delta hz), mono extend hx⟩

private theorem claimEffect {ctx : CallContext} {T : List Bytes} {owner cur : Address} {d : U256}
    {w mid w' : World} (recipient : ctx.recipient = manager)
    (unlocked : (w.transientStorage.getD ctx.recipient .empty).get unlockedSlotU256 ≠ 0)
    (inner : claimInnerPre owner ∈ T) (outer : claimOuterPre owner cur ∈ T)
    (hashed : d ≠ 0 → deltaPre ctx.caller cur ∈ T)
    (step : DonateTStoreStep ctx.recipient (deltaSlotU256 ctx.caller.toU256 cur.toU256) d w mid)
    (transient : w'.transientStorage = mid.transientStorage)
    (claim : (claimStored ctx w' (claimKey owner.toU256 cur.toU256)).toNat + d.toInt =
      ((claimStored ctx mid (claimKey owner.toU256 cur.toU256)).toNat : Int))
    (other : ∀ k, k ≠ claimKey owner.toU256 cur.toU256 → ¬ ClaimPermissionSlot T k.toNat →
      claimStored ctx w' k = claimStored ctx mid k) :
    ClaimMintBurnWorldEffect T ctx.caller owner cur d w w' := by
  have storeSame (key : U256) : claimStored ctx mid key = claimStored ctx w key := by
    unfold claimStored
    rw [step.state]
  rw [storeSame] at claim
  have balance (v : World) : claimBalance v cur owner = (claimStored ctx v (claimKey owner.toU256 cur.toU256)).toNat := by
    rw [claimBalance_eq, claimStored, recipient]
    rfl
  refine ⟨(v4_unlocked_eq_tload w).mpr (recipient ▸ unlocked), inner, outer, hashed, ?_, ?_, ?_⟩
  · rw [transient]
    rw [recipient] at step
    exact ⟨rfl, step.otherAcct, step.slotVal, step.intAdd, step.countVal, step.otherSlot⟩
  · rwa [balance, balance]
  · intro k hk hne hnperm
    have id : k.toU256.toNat = k := U256.toNat_toU256_of_lt hk
    have hclaim : k.toU256 ≠ claimKey owner.toU256 cur.toU256 := by
      intro he
      apply hne
      exact id.symm.trans ((congrArg U256.toNat he).trans (claimSlot_eq cur owner))
    have h := (other k.toU256 hclaim (by rwa [id])).trans (storeSame _)
    unfold claimStored at h
    rw [recipient] at h
    exact congrArg U256.toNat h

private theorem raw_delta_ne_count {T : List Bytes} {caller : Address} {currency : U256}
    (apart : PreApart (T ++ constantPres))
    (hashed : deltaPre caller (currency &&& mask160).toAddress ∈ T) :
    deltaSlotU256 caller.toU256 currency ≠ countSlotU256 := by
  let cur := (currency &&& mask160).toAddress
  have masked : currency &&& mask160 = cur.toU256 := by
    dsimp only [cur]
    rw [mask160_and_toAddress_toU256, toAddress_toU256]
  have slot : deltaSlotU256 caller.toU256 currency = deltaSlotU256 caller.toU256 cur.toU256 := by
    unfold deltaSlotU256
    rw [masked, mask160_and_toAddress_toU256 cur.toU256, toAddress_toU256]
  rw [slot, deltaSlotU256_eq, Blanc.Lift.UniswapV4.PoolManager.countSlotU256_eq]
  intro he
  have h := congrArg U256.toNat he
  rw [U256.toNat_toU256_of_lt (hashSlot_lt _ _), U256.toNat_toU256_of_lt (show countSlot < 2 ^ 256 from Nat.mod_lt _ (by decide))] at h
  exact deltaSlot_ne_constantSlot apart hashed (s := "NonzeroDeltaCount") (by decide) slotOffsets_max_mem h

/-- The claim supply and signed deltas change by opposite amounts in every successful mint and burn. -/
theorem segmentRulesAt_claimMintBurn {F : Frame.Run.Node}
    (selector : calldataSelector F.start.context.calldata = 0x156e29f6 ∨
      calldataSelector F.start.context.calldata = 0xf5298aca) : SegmentRulesAt F := by
  intro S prev n m G frame finished _ sized start finish _ _ _ _ _ apart fresh parse related
  obtain ⟨out, st, raw⟩ := rawFinished_form finished
  have hlen := And.intro (manager_frame_dispatch frame finished sized).1 sized.1
  have recipient : F.start.context.recipient = manager := beq_iff_eq.mp frame.runsAs
  let ctx := F.start.context
  let amount := UniswapV4.PoolManager.calldataWord ctx.calldata 0x44
  let owner := (UniswapV4.PoolManager.calldataWord ctx.calldata 4).toAddress
  let cur := (UniswapV4.PoolManager.calldataWord ctx.calldata 0x24 &&& mask160).toAddress
  have clean : UniswapV4.PoolManager.calldataWord ctx.calldata 0x24 &&& mask160 = cur.toU256 := by
    dsimp only [cur]
    rw [mask160_and_toAddress_toU256, toAddress_toU256]
  rcases selector with mint | burn
  · have observed := mint_frame_spine frame.code frame.entered raw (by trivial) hlen mint
    obtain ⟨hp, hn, world, noSpawn, inner, outer, hashed, _⟩ :=
      observedClaimInputs (S := S) raw observed (fun _ _ => trivial) start finish
    subst prev
    subst n
    have body := mint_outcome frame.code frame.entered raw hlen mint
      (fun h => raw_delta_ne_count apart (hashed h))
    change MintBodyEffect ctx owner _ amount (nodeWorldN F) st.world at body
    rw [← world, clean] at body
    obtain ⟨mid, credit, step, adds, store⟩ := body.claimStep
    refine (claimEffect recipient body.unlocked inner outer (d := 0 - amount)
      (fun hnz => hashed fun hz => hnz (by rw [show amount = 0 from hz]; rfl)) step
      store.transient ?_ (fun k ne _ => store.other k ne)).segment rfl noSpawn apart fresh parse related
    rw [store.writes, neg_u256_toInt_of_lt body.fits, adds, Nat.cast_add, add_neg_cancel_right]
  · have observed := burn_frame_spine frame.code frame.entered raw (by trivial) hlen burn
    obtain ⟨hp, hn, world, noSpawn, inner, outer, hashed, hx⟩ :=
      observedClaimInputs (S := S) raw observed (fun hsub h ns noOp nm => (h ns noOp nm).mono hsub)
        start finish
    subst prev
    subst n
    have body := burn_outcome frame.code frame.entered raw hlen burn
      (fun h => raw_delta_ne_count apart (hashed h))
    change BurnBodyEffect ctx owner _ amount (nodeWorldN F) st.world at body
    rw [← world, clean] at body
    obtain ⟨mid, debit, step, branch⟩ := body.claimStep
    have signed : amount.toInt = (amount.toNat : Int) := by
      have small := body.fits
      unfold U256.toInt
      rw [ite_eq_left (by omega)]
    have done (transient : (nodeWorldN m).transientStorage = mid.transientStorage)
        (value : (claimStored ctx (nodeWorldN m) (claimKey owner.toU256 cur.toU256)).toNat + amount.toNat =
          (claimStored ctx mid (claimKey owner.toU256 cur.toU256)).toNat)
        (other : ∀ k, k ≠ claimKey owner.toU256 cur.toU256 → ¬ ClaimPermissionSlot (S ++ segPreN F m) k.toNat →
          claimStored ctx (nodeWorldN m) k = claimStored ctx mid k) :=
      (claimEffect recipient body.unlocked inner outer hashed step transient
        (by rw [signed]; exact_mod_cast value) other).segment (F := F) (prev := none) rfl noSpawn apart fresh parse related
    rcases branch with ⟨store, val⟩ | ⟨wa, val, ns, noOp, nonmax, permit, store, sub⟩
    · exact done store.transient (store.writes ▸ val) (fun k ne _ => store.other k ne)
    · have permitted : ClaimPermissionSlot (S ++ segPreN F m)
          (claimAllowKey owner.toU256 ctx.caller.toU256 cur.toU256).toNat := by
        apply hx ns
        · unfold claimStored at noOp
          rwa [step.state] at noOp
        · unfold claimStored at nonmax
          rwa [step.state] at nonmax
      have distinct : claimKey owner.toU256 cur.toU256 ≠ claimAllowKey owner.toU256 ctx.caller.toU256 cur.toU256 := by
        intro he
        have bad := ClaimPermissionSlot.not_claimWord (id := cur.toU256) apart inner
          (claimWordPre_currency owner cur ▸ outer) (by decide : 0 < 8)
        apply bad
        rw [← claimKey_toNat, he]
        exact permitted
      apply done (store.transient.trans permit.transient)
      · rw [store.writes, sub, permit.other _ distinct]
      · intro k ne np
        exact (store.other k ne).trans (permit.other k (fun eq => np (eq ▸ permitted)))

/-- Stores confined to one claim balance and to permission words keep the range words. -/
private theorem claimStores_rangeWords {ctx : CallContext} {T : List Bytes} {owner cur : Address}
    {w mid w' : World} (recipient : ctx.recipient = manager) (apart : PreApart (T ++ constantPres))
    (inner : claimInnerPre owner ∈ T) (outer : claimOuterPre owner cur ∈ T) (state : mid.state = w.state)
    (other : ∀ k, k ≠ claimKey owner.toU256 cur.toU256 → ¬ ClaimPermissionSlot T k.toNat →
      claimStored ctx w' k = claimStored ctx mid k) : RangeWordsKept T w w' := by
  rw [← claimWordPre_currency] at outer
  refine .of_claims apart inner inner outer outer fun k hk ne _ noPerm => ?_
  have id : k.toU256.toNat = k := U256.toNat_toU256_of_lt hk
  have hclaim : k.toU256 ≠ claimKey owner.toU256 cur.toU256 := by
    intro he
    apply ne
    rw [claimWordPre_currency]
    exact id.symm.trans ((congrArg U256.toNat he).trans (claimSlot_eq cur owner))
  have h := other k.toU256 hclaim (by rwa [id])
  unfold claimStored at h
  rw [recipient, state] at h
  exact congrArg U256.toNat h

/-- Claim creation and redemption write the owner's claim balance and permission words only, so
they keep the fee growth inside every listed range. -/
theorem growthFrameAt_claimMintBurn {F : Frame.Run.Node}
    (selector : calldataSelector F.start.context.calldata = 0x156e29f6 ∨
      calldataSelector F.start.context.calldata = 0xf5298aca) : GrowthFrameAt F :=
  growthFrameAt_of_words fun S prev n m frame finished sized start finish _ apart => by
    obtain ⟨out, st, raw⟩ := rawFinished_form finished
    have hlen := And.intro (manager_frame_dispatch frame finished sized).1 sized.1
    have recipient : F.start.context.recipient = manager := beq_iff_eq.mp frame.runsAs
    let ctx := F.start.context
    let amount := UniswapV4.PoolManager.calldataWord ctx.calldata 0x44
    let owner := (UniswapV4.PoolManager.calldataWord ctx.calldata 4).toAddress
    let cur := (UniswapV4.PoolManager.calldataWord ctx.calldata 0x24 &&& mask160).toAddress
    have clean : UniswapV4.PoolManager.calldataWord ctx.calldata 0x24 &&& mask160 = cur.toU256 := by
      dsimp only [cur]
      rw [mask160_and_toAddress_toU256, toAddress_toU256]
    rcases selector with mint | burn
    · have observed := mint_frame_spine frame.code frame.entered raw (by trivial) hlen mint
      obtain ⟨hp, hn, world, _, inner, outer, hashed, _⟩ :=
        observedClaimInputs (S := S) raw observed (fun _ _ => trivial) start finish
      subst prev
      subst n
      have body := mint_outcome frame.code frame.entered raw hlen mint
        (fun h => raw_delta_ne_count apart (hashed h))
      change MintBodyEffect ctx owner _ amount (nodeWorldN F) st.world at body
      rw [← world, clean] at body
      obtain ⟨mid, credit, step, adds, store⟩ := body.claimStep
      exact claimStores_rangeWords recipient apart inner outer step.state (fun k ne _ => store.other k ne)
    · have observed := burn_frame_spine frame.code frame.entered raw (by trivial) hlen burn
      obtain ⟨hp, hn, world, _, inner, outer, hashed, hx⟩ :=
        observedClaimInputs (S := S) raw observed (fun hsub h ns noOp nm => (h ns noOp nm).mono hsub)
          start finish
      subst prev
      subst n
      have body := burn_outcome frame.code frame.entered raw hlen burn
        (fun h => raw_delta_ne_count apart (hashed h))
      change BurnBodyEffect ctx owner _ amount (nodeWorldN F) st.world at body
      rw [← world, clean] at body
      obtain ⟨mid, debit, step, branch⟩ := body.claimStep
      rcases branch with ⟨store, val⟩ | ⟨wa, val, ns, noOp, nonmax, permit, store, sub⟩
      · exact claimStores_rangeWords recipient apart inner outer step.state (fun k ne _ => store.other k ne)
      · have permitted : ClaimPermissionSlot (S ++ segPreN F m)
            (claimAllowKey owner.toU256 ctx.caller.toU256 cur.toU256).toNat := by
          apply hx ns
          · unfold claimStored at noOp
            rwa [step.state] at noOp
          · unfold claimStored at nonmax
            rwa [step.state] at nonmax
        exact claimStores_rangeWords recipient apart inner outer step.state fun k ne np =>
          (store.other k ne).trans (permit.other k (fun eq => np (eq ▸ permitted)))

end Blanc.V4.Proof

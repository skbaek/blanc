import Blanc.Lift.UniswapV4.PoolManager.TakeEntry
import Blanc.Uniswap.V4.Proof.SegmentClear
import Blanc.Uniswap.V4.Proof.SegmentDonate
import Blanc.Uniswap.V4.Proof.SegmentCollectProtocolFees

/-! Segment accounting after a public withdrawal's external transfer. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- Every withdrawal segment that starts at the transfer's return satisfies the
accounting rule. This includes children that finish immediately at their entry. -/
theorem take_resumed_segment {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node} {S : List Bytes} {G : Ghost}
    (frame : ManagerFrame F) (fin : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x0b0d9c09)
    (start : SegStartDone F prev n) (previous : prev ≠ none)
    (finish : SegEndN n m) (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n)) (related : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' := by
  obtain ⟨out, sf, raw⟩ : ∃ out sf, F.exit = .ok (.finished out sf) := by
    obtain ⟨e, eq⟩ := rawFinished_ok fin
    rw [eq] at fin
    cases e with
    | finished out sf => exact ⟨out, sf, eq⟩
    | reverted | halted => cases fin
  obtain ⟨site, resumed, prefixPath, next, tail⟩ := manager_take_call_path frame raw sized entry
  obtain ⟨_, physical, member, call, _, sp, spawn, _, _, _, native, token⟩ :=
    manager_take_message frame raw sized entry
  have same := transfer_only_call prefixPath next tail member call
  subst physical
  have pend (c : Address) : pendingOf c F.start.context (nodeSpawn site) = 0 := by
    rw [spawn]
    apply currency_transfer_pending
    by_cases zero : (Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0)).toAddress = 0
    · exact Or.inl (native zero).2.2
    · exact Or.inr (token zero).2.2.1
  have post (nx : Frame.Run.Node) (hn : site.parentNext = some nx) : PostCallQuiet nx :=
    (Option.some.inj (next.symm.trans hn)) ▸ tail
  rcases start with ⟨noPrev, _⟩ | ⟨c, rfl, inFrame, ran, after⟩ | ⟨rfl, inFrame, done⟩
  · exact (previous noPrev).elim
  · have same := transfer_only_call prefixPath next tail inFrame (isRanCall_isCallNode ran).1
    subst c
    exact quiet_resumed_segment post (Or.inr after) finish code fresh parse related (fun c => (pend c).ge)
  · have same := transfer_only_call prefixPath next tail inFrame (isDoneCall_isCall done)
    subst n
    exact quiet_resumed_segment post (Or.inl ⟨rfl, done⟩) finish code fresh parse related (fun c => (pend c).ge)

/-- The debit at entry pays for the transfer opened at the end of the segment. -/
private theorem take_entry_segment {F m : Frame.Run.Node} {S : List Bytes} {G : Ghost}
    {cur : Address} {amt : U256} (small : amt.toNat < 2 ^ 127) (unlocked : Unlocked (nodeWorldN F))
    (apart : PreApart (S ++ segPreN F m ++ constantPres))
    (member : 0 - amt ≠ 0 → deltaPre F.start.context.caller cur ∈ S ++ segPreN F m)
    (step : DonateTStoreStep manager (deltaSlotU256 F.start.context.caller.toU256 cur.toU256)
      (0 - amt) (nodeWorldN F) (nodeWorldN m))
    (pend : ∀ c, pendingOf c F.start.context (nodeSpawn m) = 0)
    (allowance : openedAllow cur F.start.context (nodeSpawn m) ≤ amt.toNat ∧
      ∀ c, c ≠ cur → openedAllow c F.start.context (nodeSpawn m) = 0)
    (fresh : FreshZero S (segPreN F m) (nodeWorldN F))
    (parse : ParseZero S (S ++ segPreN F m) (nodeWorldN F)) (related : RelOn S (nodeWorldN F) G) :
    ∃ G', RelOn (S ++ segPreN F m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S none F m G G' := by
  obtain ⟨rel, extend⟩ := extend_segment_book_of_words fresh parse related (.refl _)
  have persistent (k : Nat) : sload manager (nodeWorldN m) k = sload manager (nodeWorldN F) k := by
    unfold sload
    rw [step.state]
  have keeps := donateTStoreStep_const_eq apart member step
  have hs : syncedCurrency (nodeWorldN m) = syncedCurrency (nodeWorldN F) :=
    congrArg wordAddr (keeps "Currency" (Or.inr (Or.inl rfl)))
  have unlocked' : Unlocked (nodeWorldN m) := by
    unfold Unlocked
    rw [show unlockedSlot = stringSlot "Unlocked" from rfl, keeps "Unlocked" (Or.inl rfl)]
    exact unlocked
  refine ⟨_, relOn_sload persistent rel, ⟨?_, fun _ _ h => Or.inl ⟨hs.symm.trans h,
    keeps "ReservesOf" (Or.inr (Or.inr rfl))⟩, fun h => (unlocked h).elim, fun _ h => (unlocked' h).elim,
    fun _ _ => unlocked', ?_, fun k hk ha => ⟨persistent k, donateTStoreStep_frame member step hk ha⟩,
    fun k _ _ => persistent k⟩⟩
  · intro c
    have diff := donateTStoreStep_deltaSum apart small member step c
    have changeBook : book (S ++ segPreN F m) (nodeWorldN m) (extendGhost S G) c =
        book S (nodeWorldN F) G c - (if cur = c then (amt.toNat : ℚ) else 0) := by
      rw [← extend c]
      unfold book claimBalance protocolFeesAccrued
      simp only [persistent, diff, add_sub_assoc]
    have credit := creditStatic_nonneg_of_synced (F := F) (prev := none) hs c
    rw [changeBook, pend c]
    simp only [startSpawnN, Option.bind, pendingOf, Int.cast_zero, add_zero]
    by_cases eq : cur = c
    · subst c
      rw [ite_eq_left rfl]
      have bound : (openedAllow cur F.start.context (nodeSpawn m) : ℚ) ≤ amt.toNat := by
        exact_mod_cast allowance.1
      linarith
    · rw [ite_eq_right eq, sub_zero, allowance.2 c (Ne.symm eq), Nat.cast_zero, add_zero]
      exact le_add_of_nonneg_right credit
  · have fresh' : FreshIn S (S ++ segPreN F m) (nodeWorldN F) := fun x hx old =>
      fresh x ((List.mem_append.mp hx).resolve_left old) old
    rw [← nonzeroDeltas_extend (fun x hx => List.mem_append_left (segPreN F m) hx) fresh']
    exact donateTStoreStep_count apart member step

/-- Every segment of the deployed manager's public withdrawal obeys the accounting rule. -/
theorem segmentRulesAt_take {F : Frame.Run.Node}
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x0b0d9c09) : SegmentRulesAt F := by
  intro S prev n m G frame fin _ sized start finish _ _ code apart fresh parse related
  by_cases previous : prev = none
  case neg => exact take_resumed_segment frame fin sized entry start previous finish code fresh parse related
  subst prev
  have nEntry : n = F := by
    rcases start with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
    · exact h
    · cases h
    · cases h
  subst n
  obtain ⟨out, sf, raw⟩ : ∃ out sf, F.exit = .ok (.finished out sf) := by
    obtain ⟨e, eq⟩ := rawFinished_ok fin
    rw [eq] at fin
    cases e with
    | finished out sf => exact ⟨out, sf, eq⟩
    | reverted | halted => cases fin
  obtain ⟨site, resumed, path, next, tail⟩ := manager_take_call_path frame raw sized entry
  obtain ⟨transfer, ⟨physical, mem, call, world, sp, spawn, kind, _, _, native, token⟩, written, accounting⟩ :=
    manager_take_posting frame raw sized entry
  have same := transfer_only_call path next tail mem call
  subst physical
  have endSite : m = site := by
    by_contra ne
    rcases finish.2.2.2 site mem (path.boundary finish.1 finish.2.1) (Ne.symm ne) with quiet | ⟨eq, _⟩
    · rw [call, Bool.true_or] at quiet
      cases quiet
    · rw [eq, managerFrame_entry_not_call frame] at call
      cases call
  subst m
  let tok := Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0)
  let amt := Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0)
  obtain ⟨_, unlocked, small, clean, _, _⟩ := manager_take_debit frame fin sized entry
  have canonical : tok.toAddress.toU256 = tok := u256_toAddress_of_and_mask160 clean
  have member (nz : 0 - amt ≠ 0) : deltaPre F.start.context.caller tok.toAddress ∈ S ++ segPreN F site :=
    List.mem_append_right _ (written site mem (by rw [call, Bool.true_or]) nz)
  have distinct (nz : 0 - amt ≠ 0) : deltaSlotU256 F.start.context.caller.toU256 tok ≠ countSlotU256 := by
    intro eq
    rw [← canonical, deltaSlotU256_eq, Blanc.V4.Proof.countSlotU256_eq] at eq
    have slots := congrArg U256.toNat eq
    rw [U256.toNat_toU256_of_lt (hashSlot_lt _ _),
      U256.toNat_toU256_of_lt (by unfold countSlot stringSlot; exact Nat.mod_lt _ (by decide))] at slots
    exact clear_delta_ne_const apart (member nz) (mem_constantPres_of_name "NonzeroDeltaCount" (by decide)) slots
  have mgr : F.start.context.recipient = manager := eq_of_beq frame.runsAs
  apply take_entry_segment small unlocked apart member
  · simpa only [nodeWorldN, world, canonical, ← mgr] using accounting distinct
  · intro c
    rw [spawn]
    apply currency_transfer_pending
    by_cases zero : tok.toAddress = 0
    · exact Or.inl (native zero).2.2
    · exact Or.inr (token zero).2.2.1
  · rw [spawn]
    exact currency_transfer_allowance kind native token
  · exact fresh
  · exact parse
  · exact related

end Blanc.V4.Proof

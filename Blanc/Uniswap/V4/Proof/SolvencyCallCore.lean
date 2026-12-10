import Blanc.Uniswap.V4.Proof.FeeAccrualCallBooks
import Blanc.Uniswap.V4.Headline.Solvency
import Blanc.Lift.UniswapV4.PoolManager.LockFlag

/-!
# Shared call-view core for native Uniswap v4 solvency proofs

Provides the shared fixed-seed infrastructure used by both `SolvencyTokenProof.lean` and
`SolvencyEtherProof.lean`, working natively on Jaune's `Frame.Run` and `Blanc.Chain.CallView`
without point lists, `Scan`, or `StackLocks`:

* equal-membership congruence for `book`, `deltaPresOf`, and `nonzeroDeltas`;
* `LockFactsOn S w` and its transport across `WordsEq`, transient drops, and manager segments;
* `book_freshManager_zero` and `obligations_le_book_on`;
* `retainedFrame_locked` (dual of `retainedFrame_unlocked` via `managerFrame_finishLocked`);
* the 1-line pending-amount lock invariant helpers (`segment_pending_lock`, `callRan_locked_back`);
* `AlongCalls`, a property of every call that ran code, read with the amounts the
  after-hook calls enclosing it leave unposted (`callPending`). Both proofs carry their invariant
  in this form, so it is known inside a session and not only where the manager is locked.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PoolManager

open Classical

/-! ## 1. Small helpers on `WordsEq`, `FrameEntryFacts`, and `KeepsPoolPrices` -/

theorem wordsEq_symm {w w' : World} (h : WordsEq w w') : WordsEq w' w :=
  ⟨fun k => (h.1 k).symm, fun k => (h.2 k).symm⟩

theorem FrameEntryFacts.spineHasCode_core {F w : Frame.Run.Node} (facts : FrameEntryFacts F)
    (inSpine : w ∈ Frame.Run.spine F.run) : (w.start.state.world.state.get manager).code.size ≠ 0 := by
  change (w.start.state.world.state.getCode manager).size ≠ 0
  rw [facts.spineCode inSpine]
  exact managerCode_size_ne

theorem FrameEntryFacts.frameSized_core {F : Frame.Run.Node} (facts : FrameEntryFacts F) :
    FrameSized F :=
  ⟨facts.calldata.trans (by decide), frame_spine_reply_length_lt facts.noStateGas
    (Blanc.Chain.entered_memoryPotential_lt facts.entered)⟩

theorem finishNode_managerKept_core {F w : Frame.Run.Node} (facts : FrameEntryFacts F)
    (inSpine : w ∈ Frame.Run.spine F.run) (finishes : IsFinishNode w = true)
    {e : Frame.Exit} (exited : F.exit = .ok e) :
    AccountKept manager (nodeWorldN w) e.state.world := by
  have safe := code_spine_safe facts.entered.pc facts.executes w inSpine
  have code := facts.spineHasCode_core inSpine
  obtain ⟨_, eqExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F w).mpr inSpine
  have exitHere := eqExit.trans exited
  unfold IsFinishNode at finishes
  split at finishes
  · rename_i out s head
    have exitHead : w.exit = .ok (.finished out s) := by
      rcases w with ⟨r, raw, run⟩
      cases run with
      | halt => exact Frame.Run.Head.halt.inj head
      | next | callDone | callRan | callDoneEnd | callRanEnd => cases head
    have eq := Except.ok.inj (exitHere.symm.trans exitHead)
    rw [eq]
    exact finished_node_keeps_account (protected_of_code code) (fun h => (safe h).1) head
  · cases finishes

theorem keepsPoolPrices_of_sload {S : List Bytes} {before after : World}
    (words : ∀ k, sload manager after k = sload manager before k) :
    KeepsPoolPrices S before after := by
  intro key _ nonzero
  simpa only [sqrtPrice, slot0, words] using nonzero

theorem keepsPoolPrices_trans {S : List Bytes} {w₁ w₂ w₃ : World}
    (h₁ : KeepsPoolPrices S w₁ w₂) (h₂ : KeepsPoolPrices S w₂ w₃) :
    KeepsPoolPrices S w₁ w₃ :=
  fun key hkey hnz => h₂ key hkey (h₁ key hkey hnz)

theorem isFinishNode_nodeSpawn_none {w : Frame.Run.Node} (h : IsFinishNode w = true) :
    nodeSpawn w = none := by
  rcases w with ⟨r, out, run⟩
  cases run <;> simp only [IsFinishNode, Frame.Run.Node.head, reduceCtorEq] at h
  rfl

theorem pendingOf_finishNode {c : Address} {ctx : CallContext} {w : Frame.Run.Node}
    (h : IsFinishNode w = true) : pendingOf c ctx (nodeSpawn w) = 0 := by
  rw [isFinishNode_nodeSpawn_none h]
  rfl

theorem openedAllow_finishNode {c : Address} {ctx : CallContext} {w : Frame.Run.Node}
    (h : IsFinishNode w = true) : openedAllow c ctx (nodeSpawn w) = 0 := by
  rw [isFinishNode_nodeSpawn_none h]
  rfl

/-! ## 2. Equal-membership congruence over fixed seeds -/

theorem deltaPresOf_congr {S S' : List Bytes} (heq : ∀ x, x ∈ S ↔ x ∈ S') (x : Bytes) :
    x ∈ deltaPresOf S' ↔ x ∈ deltaPresOf S := by
  simp only [mem_deltaPresOf_iff, heq]

theorem nonzeroDeltas_congr {S S' : List Bytes} (heq : ∀ x, x ∈ S ↔ x ∈ S') (w : World) :
    nonzeroDeltas S' w = nonzeroDeltas S w := by
  unfold nonzeroDeltas
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup ((List.nodup_dedup _).filter _)
    ((List.nodup_dedup _).filter _)).mpr fun x => ?_)
  show x ∈ (deltaPresOf S').filter _ ↔ x ∈ (deltaPresOf S).filter _
  simp only [List.mem_filter, deltaPresOf_congr heq]

theorem book_congr {S S' : List Bytes} (heq : ∀ x, x ∈ S ↔ x ∈ S') (w : World) (G : Ghost)
    (c : Address) : book S' w G c = book S w G c := by
  have hsub : ∀ x ∈ S, x ∈ S' := fun x hx => (heq x).mp hx
  have hsub' : ∀ x ∈ S', x ∈ S := fun x hx => (heq x).mpr hx
  unfold book
  have h1 : ((claimHoldersOf S').map fun h =>
      if claimOuterPre h c ∈ S' then (claimBalance w c h : ℚ) else 0).sum =
      ((claimHoldersOf S).map fun h =>
        if claimOuterPre h c ∈ S then (claimBalance w c h : ℚ) else 0).sum := by
    unfold claimHoldersOf
    refine sum_dedup_ext (mem_filterMap_sub hsub _) (fun h hh hn => ?_) (fun h _ => ?_)
    · exact absurd (mem_filterMap_sub hsub' _ h hh) hn
    · simp only [heq]
  have h2 : (if feesPre c ∈ S' then (protocolFeesAccrued w c : ℚ) else 0) =
      (if feesPre c ∈ S then (protocolFeesAccrued w c : ℚ) else 0) := by
    simp only [heq]
  have h3 : ((poolKeysOf S').map fun key => match key.side c with
      | some i => (G key).potential i | none => 0).sum =
      ((poolKeysOf S).map fun key => match key.side c with
      | some i => (G key).potential i | none => 0).sum := by
    unfold poolKeysOf
    refine sum_dedup_ext (fun key hk => List.mem_dedup.mp (poolKeysOf_mono hsub key (List.mem_dedup.mpr hk)))
      (fun key hk hn => absurd (List.mem_dedup.mp (poolKeysOf_mono hsub' key (List.mem_dedup.mpr hk))) hn)
      (fun _ _ => rfl)
  have h4 : ((deltaAccountsOf S' c).map fun a => (delta w a c : ℚ)).sum =
      ((deltaAccountsOf S c).map fun a => (delta w a c : ℚ)).sum := by
    unfold deltaAccountsOf
    refine sum_dedup_ext (mem_filterMap_sub hsub _)
      (fun a ha hn => absurd (mem_filterMap_sub hsub' _ a ha) hn) (fun _ _ => rfl)
  rw [h1, h2, h4, add_left_inj, add_right_inj]
  exact h3

theorem segPreN_mem_fixed {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {listed : List Bytes}
    (retained : ∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block))
    (runsAs : RunsAs manager F.start.context = true)
    (start : SegStartDone F prev n) :
    ∀ pre ∈ segPreN n m, pre ∈ managerHashed hist ++ listed := by
  intro pre member
  obtain ⟨node, inSegment, hashed⟩ := List.mem_filterMap.mp member
  have inSpine : node ∈ Frame.Run.spine n.run := List.mem_of_mem_take inSegment
  obtain ⟨earlierNodes, suffix⟩ := Blanc.Lift.Keys.spine_split_of_mem start.mem
  have inFrame : node ∈ Frame.Run.spine F.run := suffix.symm ▸ List.mem_append_right _ inSpine
  exact List.mem_append_left _
    (spine_hashes_mem_managerHashed inHistory retained runsAs node inFrame pre hashed)

theorem mem_fixed_append_segPreN {S seg : List Bytes} (tracked : ∀ x ∈ seg, x ∈ S) (x : Bytes) :
    x ∈ S ↔ x ∈ S ++ seg := by
  rw [List.mem_append]
  exact ⟨Or.inl, fun h => h.elim id (tracked x)⟩

theorem preApart_of_noSlotCollision {hist : History} {listed : Finset Bytes}
    (separated : NoSlotCollision hist listed) :
    PreApart (managerHashed hist ++ listed.toList) := by
  apply separated.preApart
  intro pre member
  exact List.mem_append_left _ member

/-! ## 3. Lock facts over fixed seeds -/

/-- The delta count matches the number of nonzero tracked deltas, and while locked every tracked
delta slot holds zero. -/
structure LockFactsOn (S : List Bytes) (w : World) : Prop where
  count : deltaCount w = nonzeroDeltas S w
  lockedZero : Locked w → ∀ x ∈ deltaPresOf S, tload manager w (hashSlot x 0) = 0

theorem LockFactsOn.of_words {S : List Bytes} {w w' : World} (h : LockFactsOn S w)
    (hw : WordsEq w w') : LockFactsOn S w' where
  count := by rw [deltaCount_words hw, h.count, nonzeroDeltas_words hw]
  lockedZero := fun hl x hx => by
    rw [hw.2]
    exact h.lockedZero ((locked_words hw).mp hl) x hx

theorem LockFactsOn.of_emptyTransient {S : List Bytes} {w : World}
    (ht : ∀ k, tload manager w k = 0) : LockFactsOn S w where
  count := by rw [nonzeroDeltas_drop ht]; exact ht _
  lockedZero := fun _ _ _ => ht _

theorem tload_of_emptyTransient (a : Address) {w : World} (he : w.transientStorage = .empty)
    (k : Nat) : tload a w k = 0 := by
  have h : (w.transientStorage.getD a Storage.empty).isEmpty = true := by rw [he]; rfl
  unfold tload Storage.get
  rw [Std.TreeMap.getD_of_isEmpty h]
  rfl

theorem tload_stateWorld_zero (s : State) (k : Nat) : tload manager (stateWorld s) k = 0 :=
  tload_of_emptyTransient manager rfl k

theorem locked_stateWorld (s : State) : Locked (stateWorld s) :=
  tload_stateWorld_zero s unlockedSlot

theorem LockFactsOn.of_segment {F n m : Frame.Run.Node} {S : List Bytes}
    {prev : Option Frame.Run.Node} {G G' : Ghost}
    (h : LockFactsOn S (nodeWorldN n)) (apart : PreApart S)
    (tracked : ∀ x ∈ segPreN n m, x ∈ S)
    (eff : SegmentEffectStatic F S prev n m G G') : LockFactsOn S (nodeWorldN m) := by
  have heq := mem_fixed_append_segPreN tracked
  refine ⟨?_, ?_⟩
  · have hcount := eff.count
    rw [nonzeroDeltas_congr heq, h.count] at hcount
    have hlt1 := tload_lt manager (nodeWorldN m) countSlot
    have hlt2 := count_fits S (nodeWorldN m) apart
    unfold deltaCount at hcount hlt1 ⊢
    omega
  · intro hl x hx
    have hx' : x ∈ deltaPresOf (S ++ segPreN n m) := (deltaPresOf_congr heq x).mpr hx
    by_cases hln : Locked (nodeWorldN n)
    · rw [(eff.lockedKeeps hln).1 x hx']
      exact h.lockedZero hln x hx
    · obtain ⟨-, hcnt0, hkeep⟩ := eff.relock hln hl
      rw [hkeep x hx']
      have hnz0 : nonzeroDeltas S (nodeWorldN n) = 0 := h.count.symm.trans hcnt0
      exact deltas_zero_of_count hnz0 x hx

/-! ## 4. Fresh manager book zero and obligations bound -/

/-- At a fresh block end, every tracked record slot holds zero, so the book of the empty ghost
is zero. -/
theorem book_freshManager_zero {s : State} {S : List Bytes} (fresh : FreshManager s)
    (apart : PreApart S) (c : Address) : book S (stateWorld s) emptyGhost c = 0 := by
  have zero {pre : Bytes} (member : pre ∈ S) :
      sload manager (stateWorld s) (hashSlot pre 0) = 0 := by
    have clear := apart.2 pre member 0 (mem_slotOffsets (by decide)) ownerSlot (by decide)
    rcases fresh.2 (hashSlot pre 0).toU256 with atOwner | empty
    · rw [U256.toNat_toU256_of_lt (hashSlot_lt pre 0)] at atOwner
      exact (clear atOwner).elim
    · change ((s.getStorage manager).get (hashSlot pre 0).toU256).toNat = 0
      rw [empty, U256.toNat_zero]
  unfold book
  have h1 : ((claimHoldersOf S).map fun h =>
      if claimOuterPre h c ∈ S then (claimBalance (stateWorld s) c h : ℚ) else 0).sum = 0 := by
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨h, -, rfl⟩ := List.mem_map.mp hy
    by_cases hm : claimOuterPre h c ∈ S
    · rw [ite_eq_left hm]
      unfold claimBalance
      rw [zero hm, Nat.cast_zero]
    · rw [ite_eq_right hm]
  have h2 : (if feesPre c ∈ S then (protocolFeesAccrued (stateWorld s) c : ℚ) else 0) = 0 := by
    by_cases hm : feesPre c ∈ S
    · rw [ite_eq_left hm]
      unfold protocolFeesAccrued
      rw [zero hm, Nat.cast_zero]
    · rw [ite_eq_right hm]
  have h3 : ((poolKeysOf S).map fun key => match key.side c with
      | some i => (emptyGhost key).potential i | none => 0).sum = 0 := by
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨key, -, rfl⟩ := List.mem_map.mp hy
    rcases key.side c with _ | i
    · rfl
    · exact emptyGhost_potential key i
  have h4 : ((deltaAccountsOf S c).map fun a => (delta (stateWorld s) a c : ℚ)).sum = 0 := by
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy
    unfold delta
    rw [tload_stateWorld_zero]
    rfl
  rw [h1, h2, h4, zero_add, zero_add, add_zero]
  exact h3

/-- At any world with a related ghost, the headline obligations for listed holders and positions,
together with the tracked posted deltas (signed), are bounded by the book. The deltas need not be
zero, so this reads inside a session. -/
theorem obligations_add_deltas_le_book_on {S : List Bytes} {w : World} {c : Address}
    {holders : Finset Address} {positions : Finset Pos} {G : Ghost}
    (hLS : ∀ x ∈ listedPre c holders positions, x ∈ S)
    (hrel : RelOn S w G) :
    (Blanc.V4.obligations w c holders positions : ℚ) +
        ((deltaAccountsOf S c).map fun a => (delta w a c : ℚ)).sum ≤ book S w G c := by
  have hinner : ∀ h ∈ holders, claimInnerPre h ∈ S := fun h hh => hLS _ (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_insert_self _ _⟩)))
  have houter : ∀ h ∈ holders, claimOuterPre h c ∈ S := fun h hh => hLS _ (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨h, hh, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)))
  have hread : ∀ x ∈ positions, ∀ y ∈ x.readPre, y ∈ S := fun x hx y hy => hLS _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, List.mem_toFinset.mpr hy⟩)))
  have hclaims : ((∑ h ∈ holders, claimBalance w c h : ℕ) : ℚ) ≤
      ((claimHoldersOf S).map fun h =>
        if claimOuterPre h c ∈ S then (claimBalance w c h : ℚ) else 0).sum := by
    rw [Nat.cast_sum]
    refine finset_sum_le_list_sum (List.nodup_dedup _)
      (fun h hh => mem_claimHoldersOf_iff.mpr (hinner h hh))
      (fun h hh => le_of_eq (ite_eq_left (houter h hh)).symm) (fun h _ => ?_)
    split
    · exact Nat.cast_nonneg _
    · exact le_refl _
  have hfees : ((protocolFeesAccrued w c : ℕ) : ℚ) =
      if feesPre c ∈ S then (protocolFeesAccrued w c : ℚ) else 0 := by
    rw [ite_eq_left (hLS _ (Finset.mem_insert_self _ _))]
  have hpos : ((∑ x ∈ positions, owedToPosition w c x : ℕ) : ℚ) ≤ ((poolKeysOf S).map (poolTerm G c)).sum := by
    rw [Nat.cast_sum, ← Finset.sum_fiberwise_of_maps_to (g := Pos.key) (t := positions.image Pos.key)
      (fun x hx => Finset.mem_image_of_mem _ hx)]
    have hkey : ∀ key ∈ positions.image Pos.key, key ∈ poolKeysOf S := by
      intro key hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      exact mem_poolKeysOf_iff.mpr ⟨hread x hx _ (List.mem_cons_self ..),
        hread x hx _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
    refine finset_sum_le_list_sum (List.nodup_dedup _) hkey (fun key hk => ?_)
      (fun key hk => poolTerm_nonneg hrel c hk)
    exact fiber_le_poolTerm hrel c (hkey key hk) _ (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx => hread x (Finset.mem_filter.mp hx).1)
  unfold Blanc.V4.obligations book
  rw [Nat.cast_add, Nat.cast_add]
  exact add_le_add (add_le_add (add_le_add hclaims (le_of_eq hfees)) hpos) (le_refl _)

/-- A tracked account's delta word is the word of a tracked delta preimage. -/
theorem mem_deltaAccountsOf {S : List Bytes} {a c : Address} (ha : a ∈ deltaAccountsOf S c) :
    deltaPre a c ∈ deltaPresOf S := by
  unfold deltaAccountsOf at ha
  rw [List.mem_dedup, List.mem_filterMap] at ha
  obtain ⟨x, hx, hxa⟩ := ha
  split at hxa
  · rename_i he
    rw [Option.some.injEq] at hxa
    subst hxa
    rw [he]
    exact mem_deltaPresOf_of hx he
  · cases hxa

/-- At any world with a related ghost and zero tracked deltas, the headline obligations for listed
holders and positions are bounded by the book. -/
theorem obligations_le_book_on {S : List Bytes} {w : World} {c : Address}
    {holders : Finset Address} {positions : Finset Pos} {G : Ghost}
    (hLS : ∀ x ∈ listedPre c holders positions, x ∈ S)
    (hrel : RelOn S w G)
    (hdz : ∀ x ∈ deltaPresOf S, tload manager w (hashSlot x 0) = 0) :
    (Blanc.V4.obligations w c holders positions : ℚ) ≤ book S w G c := by
  have hdel : ((deltaAccountsOf S c).map fun a => (delta w a c : ℚ)).sum = 0 := by
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    unfold delta
    rw [hdz _ (mem_deltaAccountsOf ha), Nat.cast_zero, wrapI_zero, Int.cast_zero]
  have h := obligations_add_deltas_le_book_on (G := G) hLS hrel
  rw [hdel, add_zero] at h
  exact h

/-- At any world with a related ghost, the tracked posted deltas (signed) are bounded by the book:
the claims, the fees and every pool's potential are not negative. -/
theorem deltas_le_book_on {S : List Bytes} {w : World} {G : Ghost} (hrel : RelOn S w G)
    (c : Address) :
    ((deltaAccountsOf S c).map fun a => (delta w a c : ℚ)).sum ≤ book S w G c := by
  have h1 : (0 : ℚ) ≤ ((claimHoldersOf S).map fun h =>
      if claimOuterPre h c ∈ S then (claimBalance w c h : ℚ) else 0).sum := by
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨h, -, rfl⟩ := List.mem_map.mp hy
    by_cases hm : claimOuterPre h c ∈ S
    · rw [ite_eq_left hm]
      exact Nat.cast_nonneg _
    · rw [ite_eq_right hm]
  have h2 : (0 : ℚ) ≤ (if feesPre c ∈ S then (protocolFeesAccrued w c : ℚ) else 0) := by
    by_cases hm : feesPre c ∈ S
    · rw [ite_eq_left hm]
      exact Nat.cast_nonneg _
    · rw [ite_eq_right hm]
  have h3 : (0 : ℚ) ≤ ((poolKeysOf S).map (poolTerm G c)).sum := by
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨key, hk, rfl⟩ := List.mem_map.mp hy
    exact poolTerm_nonneg hrel c hk
  unfold book
  exact le_add_of_nonneg_left (add_nonneg (add_nonneg h1 h2) h3)

/-! ## 5. Lock preservation across finished frames (`retainedFrame_locked`) -/

/-- A property of worlds that every edge of a frame's spine keeps holds at every node of the
spine. -/
private theorem spine_all_of_edges {P : World → Prop} {F : Frame.Run.Node}
    (initial : P F.start.state.world)
    (edge : ∀ w ∈ Frame.Run.spine F.run, ∀ n, w.parentNext = some n →
      P (nodeWorldN w) → P (nodeWorldN n)) :
    ∀ n ∈ Frame.Run.spine F.run, P (nodeWorldN n) := by
  intro n mem
  obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp mem
  clear mem
  induction i generalizing n with
  | zero =>
    rcases F with ⟨r, out, run⟩
    rw [spine_zero run, Option.some.injEq] at atIndex
    exact atIndex ▸ initial
  | succ i ih =>
    have before : i < (Frame.Run.spine F.run).length :=
      Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp atIndex).1
    let w := (Frame.Run.spine F.run)[i]
    have atPrior : (Frame.Run.spine F.run)[i]? = some w := List.getElem?_eq_getElem before
    exact edge w (List.mem_of_getElem? atPrior) n (spine_next F.run i w n atPrior atIndex) (ih w atPrior)

/-- Every finished frame entered with the manager locked exits with the manager locked. -/
theorem retainedFrame_locked :
    ∀ F : Frame.Run.Node, FrameEntryFacts F → Frame.rawFinished F.exit = true →
      Locked F.start.state.world → ∀ e, F.exit = .ok e → Locked e.state.world := by
  intro F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
    intro facts finished initial e exited
    have callLocked : ∀ w ∈ Frame.Run.spine F.run, IsCallNode w = true →
        ∀ next, w.parentNext = some next → Locked (nodeWorldN w) → Locked (nodeWorldN next) := by
      intro w inSpine isCall next resumes locked
      have code := facts.spineHasCode_core inSpine
      obtain ⟨_, eqExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F w).mpr inSpine
      rcases w with ⟨r, out, run⟩
      cases run with
      | halt | next => cases isCall
      | callDoneEnd stepped entered returned | callRanEnd stepped entered _ returned =>
        rw [← eqExit] at finished
        change Frame.rawFinished _ = true at finished
        rw [resumeCaller_error_raw returned] at finished
        cases finished
      | callDone stepped entered returned rest =>
        have kept := parentNext_done_keeps (by rfl) resumes (protected_of_code code)
        unfold Locked nodeWorldN
        rw [kept.tload_eq unlockedSlot]
        exact locked
      | @callRan _ f pending pc cr raw state _ stepped entered child returned rest =>
        let w : Frame.Run.Node := ⟨r, out, .callRan stepped entered child returned rest⟩
        let c : Frame.Run.Node := ⟨cr, raw, child⟩
        simp only [Frame.Run.Node.parentNext, Option.some.injEq] at resumes
        subst next
        have head : w.head = .callRan f cr raw pc state := rfl
        change Locked state.world
        cases commits : Frame.settlementCommits f raw with
        | false =>
          unfold Locked tload at locked ⊢
          rw [(undo_world_all w f cr raw pc state head commits).1]
          exact locked
        | true =>
          have childOf : Frame.Run.Node.Sub c w := List.mem_cons_self
          have smaller : Frame.Run.Node.lt c F := by
            by_cases same : w = F
            · exact .single (same ▸ childOf)
            · exact Relation.TransGen.trans (.single childOf)
                (((Frame.Run.Node.prefix_iff_mem_spine F w).mpr inSpine).lt same)
          have entersLocked : Locked c.start.state.world := by
            unfold Locked at locked ⊢
            rw [(callRan_entry_words (a := manager) head code).2.1 unlockedSlot]
            exact locked
          obtain ⟨bytes, gas, sg, world, sub, trail, success⟩ := Frame.settlementCommits_iff.mp commits
          obtain ⟨ex, rawExit, _⟩ := Except.bind_eq_ok success
          have exitsLocked := ih c smaller (facts.childAt inSpine child stepped entered)
            (Frame.finished_of_settlementCommits commits) entersLocked ex rawExit
          have kept := (return_keeps manager w f cr raw pc state head).1 ex rawExit commits
            (create_recipient_ne stepped code)
          unfold Locked at exitsLocked ⊢
          rw [kept.tload_eq unlockedSlot]
          exact exitsLocked
    obtain ⟨last, atEnd, finishes⟩ := spine_last_finish F.run finished
    have lastMem := List.mem_of_getLast? atEnd
    have keptEnd := finishNode_managerKept_core facts lastMem finishes exited
    unfold Locked
    rw [keptEnd.tload_eq unlockedSlot]
    have callCases {w next : Frame.Run.Node} (onSpine : w ∈ Frame.Run.spine F.run)
        (resumes : w.parentNext = some next) (locked : Locked (nodeWorldN w))
        (plain : ∀ pc s, w.head = .next pc s → next.start.state = s → Locked (nodeWorldN next)) :
        Locked (nodeWorldN next) := by
      rcases parentNext_head resumes with ⟨pc, s, head, state⟩ | ⟨f, res, pc, s, head, _⟩ |
        ⟨f, cr, raw, pc, s, head, _⟩
      · exact plain pc s head state
      · exact callLocked w onSpine
          (by simp only [IsCallNode, head, Frame.Run.Head.spawned?, Option.isSome_some])
          next resumes locked
      · exact callLocked w onSpine
          (by simp only [IsCallNode, head, Frame.Run.Head.spawned?, Option.isSome_some])
          next resumes locked
    by_cases managerRecipient : F.start.context.recipient = manager
    · have running : RunsAs manager F.start.context = true := beq_iff_eq.mpr managerRecipient
      have frame : ManagerFrame F := ⟨running, facts.executes managerRecipient, facts.entered, facts.noStateGas⟩
      refine managerFrame_finishLocked frame finished initial ?_ last lastMem finishes
      intro w onSpine ⟨op, opcode⟩ locked next resumes
      refine callCases onSpine resumes locked fun pc s head _ => ?_
      unfold nodeWorldN Locked tload at locked ⊢
      rw [parentNext_message_next_transient opcode head resumes]
      exact locked
    · refine spine_all_of_edges (P := Locked) initial (fun w onSpine next resumes locked => ?_) last lastMem
      refine callCases onSpine resumes locked fun pc s head state => ?_
      have other : w.start.context.recipient ≠ manager := by
        rw [spine_context F.run w onSpine]
        exact managerRecipient
      have kept := head_keeps manager w other (protected_of_code (facts.spineHasCode_core onSpine))
      unfold HeadKeeps at kept
      rw [head] at kept
      unfold nodeWorldN Locked
      rw [state, kept.tload_eq unlockedSlot]
      exact locked

/-! ## 6. Pending-amount lock invariant helpers -/

/-- Across a manager segment, if `Locked` implies `U₀ = 0` at frame entry and at segment start,
then `Locked` at segment end implies both `U₀ = 0` and `pendingOf = 0` at the end node. -/
theorem segment_pending_lock {F n m : Frame.Run.Node} {S : List Bytes}
    {prev : Option Frame.Run.Node} {G G' : Ghost} {c : Address} {U₀ : Int}
    (eff : SegmentEffectStatic F S prev n m G G')
    (hLockF : Locked F.start.state.world → U₀ = 0)
    (hLockN : Locked (nodeWorldN n) → U₀ = 0)
    (hLm : Locked (nodeWorldN m)) :
    U₀ = 0 ∧ pendingOf c F.start.context (nodeSpawn m) = 0 := by
  have hp : pendingOf c F.start.context (nodeSpawn m) = 0 := by
    by_contra hne
    exact eff.hookUnlocked c hne hLm
  have hu : U₀ = 0 := by
    by_cases hLn : Locked (nodeWorldN n)
    · exact hLockN hLn
    · exact hLockF (eff.relock hLn hLm).1
  exact ⟨hu, hp⟩

/-- If a retained manager frame resumes locked after a `callRan` node `m`, then `m` started locked
(contrapositive of `retainedSegment_priorUnlock`). -/
theorem callRan_locked_back {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    {F m u : Frame.Run.Node} (facts : FrameEntryFacts F)
    (finished : Frame.rawFinished F.exit = true)
    (retained : ∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block))
    (mMem : m ∈ Frame.Run.spine F.run) (ran : IsRanCall m = true)
    (resumes : m.parentNext = some u) (hLu : Locked (nodeWorldN u)) :
    Locked (nodeWorldN m) := by
  by_contra hUm
  have startU : SegStartDone F (some m) u := Or.inr (Or.inl ⟨m, rfl, mMem, ran, resumes⟩)
  have prior := retainedSegment_priorUnlock inHistory separated facts finished retained startU
  obtain ⟨P, hP⟩ := Blanc.Lift.Keys.spine_split_of_mem mMem
  have hPu : Frame.Run.spine F.run = (P ++ [m]) ++ Frame.Run.spine u.run := by
    rw [hP, Blanc.Lift.spine_of_parentNext_some resumes, List.append_assoc, List.singleton_append]
  have hUu := (prior m (Or.inl ⟨P ++ [m], hPu, List.mem_append_right _ (List.mem_singleton_self _)⟩)
    (isRanCall_isCallNode ran).1).2 u resumes hUm
  exact hUu hLu

/-! ## 6b. Frames recorded anywhere: the hash premise over seeds

The frame induction uses two things of the block a frame was recorded in: that what the manager
hashed in the frame is among fixed seeds (`HashedAmong`), and that the seeds, the listed preimages
and the manager's constants are apart (`PreApart`). The lemmas of this section take those two
directly, so they hold also of a frame in no block of a history: one of a block in progress.
`hashedAmong_of_retained` gives the first for a frame of a block of a history. -/

/-- **What the manager hashed in what code did is among the seeds `S₀`.** -/
def HashedAmong (S₀ : List Bytes) (items : List Item) : Prop :=
  ∀ item ∈ everywhere items, ∀ pre, managerHash? item = some pre → pre ∈ S₀

/-- What the manager hashed in what a block of a history did is among what it hashed in the
history. -/
theorem hashedAmong_of_retained {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {items : List Item}
    (retained : ∀ item ∈ everywhere items, item ∈ everywhere (blockDid block)) :
    HashedAmong (managerHashed hist) items := by
  intro item seen pre hashed
  unfold managerHashed
  exact List.mem_flatMap_of_mem inHistory
    (List.mem_filterMap.mpr ⟨item, retained item seen, hashed⟩)

/-- The seeds of a list of items cover any items found everywhere in it. -/
theorem HashedAmong.of_subset {S₀ : List Bytes} {items inner : List Item}
    (h : HashedAmong S₀ items) (sub : ∀ item ∈ everywhere inner, item ∈ everywhere items) :
    HashedAmong S₀ inner :=
  fun item seen => h item (sub item seen)

/-- The hashes on the spine of a manager frame are among the seeds. -/
theorem spine_hashes_mem_seeds {S₀ : List Bytes} {F : Frame.Run.Node}
    (hashed : HashedAmong S₀ (did F.run))
    (managerFrame : RunsAs manager F.start.context = true) :
    ∀ node ∈ Frame.Run.spine F.run, ∀ pre, hashedAt? (bare node) = some pre → pre ∈ S₀ := by
  intro node inSpine pre produced
  have inView := mem_everywhere (spine_step_mem_did F.run node inSpine)
  have running : RunsAs manager node.start.context = true := by
    rw [spine_context F.run node inSpine]
    exact managerFrame
  refine hashed _ inView pre ?_
  rw [managerHash?, ite_eq_left running]
  exact produced

/-- Hashes in a prefix of the spine are among the seeds and the listed preimages. -/
theorem priorFrameHashes_of_seeds {S₀ : List Bytes} {F n : Frame.Run.Node}
    (hashed : HashedAmong S₀ (did F.run))
    (managerFrame : RunsAs manager F.start.context = true) (listed : List Bytes) :
    PriorFrameHashes F n (S₀ ++ listed) := by
  intro earlierNodes prefixSpine pre member
  obtain ⟨node, found, produced⟩ := List.mem_filterMap.mp member
  have inSpine : node ∈ Frame.Run.spine F.run :=
    prefixSpine.symm ▸ List.mem_append_left _ found
  exact List.mem_append_left _ (spine_hashes_mem_seeds hashed managerFrame node inSpine pre produced)

/-- The hashes of a segment are among the seeds and the listed preimages. -/
theorem segPreN_mem_seeds {S₀ listed : List Bytes} {F n m : Frame.Run.Node}
    {prev : Option Frame.Run.Node} (hashed : HashedAmong S₀ (did F.run))
    (runsAs : RunsAs manager F.start.context = true) (start : SegStartDone F prev n) :
    ∀ pre ∈ segPreN n m, pre ∈ S₀ ++ listed := by
  intro pre member
  obtain ⟨node, inSegment, produced⟩ := List.mem_filterMap.mp member
  have inSpine : node ∈ Frame.Run.spine n.run := List.mem_of_mem_take inSegment
  obtain ⟨earlierNodes, suffix⟩ := Blanc.Lift.Keys.spine_split_of_mem start.mem
  have inFrame : node ∈ Frame.Run.spine F.run := suffix.symm ▸ List.mem_append_right _ inSpine
  exact List.mem_append_left _ (spine_hashes_mem_seeds hashed runsAs node inFrame pre produced)

/-- **The pool books across a segment, over seeds.** As `retainedSegment_poolBooks`, for a frame
whose manager hashes are among the seeds `S₀`, wherever it was recorded. -/
theorem seededSegment_poolBooks {S₀ listed : List Bytes} {F n m : Frame.Run.Node}
    {prev : Option Frame.Run.Node} {G : Ghost}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) (hashed : HashedAmong S₀ (did F.run))
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (staticKept : AllStaticProtectedKept F) (sized : FrameSized F)
    (start : SegStartDone F prev n) (finish : SegEndN n m)
    (priorUnlock : PriorCallsKeepUnlocked F prev n)
    (priorPrice : PriorKeepsPrice F n (S₀ ++ listed))
    (priorRelated : PriorStartsRelated F n) (recipient : RecipientOK F.start)
    (coded : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (books : RelOn (S₀ ++ listed) (nodeWorldN n) G) :
    ∃ G', RelOn (S₀ ++ listed) (nodeWorldN m) G' ∧
      SegmentEffectStatic F (S₀ ++ listed) prev n m G G' :=
  (segmentRulesDone F).fixedSeeds frame finished staticKept sized start finish
    (priorFrameHashes_of_seeds hashed frame.runsAs listed) priorUnlock priorPrice priorRelated
    recipient coded apart (segPreN_mem_seeds hashed frame.runsAs start) books

/-- A call that completes at entry returns a world with the manager's transient words as the
caller had them. -/
private theorem doneResult_tload {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    {out : Bytes} {gas : Nat} {sg : StateGasMeter} {world : World} {sub : Substate} {trail : Trail}
    (stepped : step r = .ok (.spawn f p pc))
    (entered : enter f = .done (.ok (.success out gas sg world sub trail)))
    (code : (r.state.world.state.get manager).code.size ≠ 0) (k : Nat) :
    tload manager world k = tload manager r.state.world k := by
  obtain ⟨transient, accounts⟩ := spawn_checkpoint_accounts stepped
  have protectedManager : f.checkpoint.world.state.Protected manager :=
    protected_of_code ((accounts manager).2.1.symm ▸ code)
  have kept := (enter_keeps manager f protectedManager (create_recipient_ne stepped code)).2
    out gas sg world sub trail entered
  rw [kept.tload_eq k]
  unfold tload
  rw [transient]

/-- **The calls on a frame's spine keep the manager unlocked**: a call made with the manager
unlocked returns a world with it unlocked, when it succeeds, and the frame resumes with it
unlocked. -/
def CallsKeepUnlocked (F : Frame.Run.Node) : Prop :=
  ∀ w ∈ Frame.Run.spine F.run, IsCallNode w = true →
    (∀ sp out gas sg after sub trail, nodeSpawn w = some sp →
      sp.result = .ok (.success out gas sg after sub trail) →
      Unlocked (nodeWorldN w) → Unlocked after) ∧
    (∀ resumed, w.parentNext = some resumed → Unlocked (nodeWorldN w) →
      Unlocked (nodeWorldN resumed))

/-- **A finished frame keeps the manager unlocked, over seeds.** For a frame whose manager hashes
are among the seeds `S₀`, wherever it was recorded: its calls keep the manager unlocked, and
entered with the manager unlocked it exits with the manager unlocked. -/
theorem seededFrame_unlocked {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) :
    ∀ F : Frame.Run.Node, FrameEntryFacts F → Frame.rawFinished F.exit = true →
      HashedAmong S₀ (did F.run) →
      CallsKeepUnlocked F ∧
        (Unlocked F.start.state.world → ∀ e, F.exit = .ok e → Unlocked e.state.world) := by
  intro F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
    intro facts finished hashed
    have calls : CallsKeepUnlocked F := by
      intro w inSpine isCall
      have code := facts.spineHasCode_core inSpine
      obtain ⟨_, eqExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F w).mpr inSpine
      rcases w with ⟨r, out, run⟩
      cases run with
      | halt | next => cases isCall
      | callDoneEnd stepped entered returned | callRanEnd stepped entered _ returned =>
        rw [← eqExit] at finished
        change Frame.rawFinished _ = true at finished
        rw [resumeCaller_error_raw returned] at finished
        cases finished
      | callDone stepped entered returned rest =>
        constructor
        · intro sp bytes gas sg world sub trail spawn success unlocked
          unfold nodeSpawn spawnOf bare at spawn
          dsimp only [Frame.Run.Node.head] at spawn
          cases spawn
          unfold Unlocked
          rw [doneResult_tload stepped (entered.trans (congrArg Frame.Entry.done success)) code]
          exact unlocked
        · intro next resumes unlocked
          have kept := parentNext_done_keeps (by rfl) resumes (protected_of_code code)
          change tload manager next.start.state.world unlockedSlot ≠ 0
          rw [kept.tload_eq unlockedSlot]
          exact unlocked
      | @callRan _ f pending pc cr raw state _ stepped entered child returned rest =>
        let w : Frame.Run.Node := ⟨r, out, .callRan stepped entered child returned rest⟩
        let c : Frame.Run.Node := ⟨cr, raw, child⟩
        have head : w.head = .callRan f cr raw pc state := rfl
        have childOf : Frame.Run.Node.Sub c w := List.mem_cons_self
        have smaller : Frame.Run.Node.lt c F := by
          by_cases same : w = F
          · exact .single (same ▸ childOf)
          · exact Relation.TransGen.trans (.single childOf)
              (((Frame.Run.Node.prefix_iff_mem_spine F w).mpr inSpine).lt same)
        have childEntry := facts.childAt inSpine child stepped entered
        have settled : ∀ bytes gas sg world sub trail,
            (raw >>= settle f) = .ok (.success bytes gas sg world sub trail) →
            Unlocked (nodeWorldN w) → Unlocked world := by
          intro bytes gas sg world sub trail success unlocked
          have commits := Frame.settlementCommits_iff.mpr ⟨bytes, gas, sg, world, sub, trail, success⟩
          have childHashed : HashedAmong S₀ (did child) :=
            hashed.of_subset fun item seen =>
              everywhere_of_spine F.run inSpine item
                (everywhere_of_keptChild stepped entered child returned rest
                  (by simp only [success, succeeded]) item seen)
          have entersUnlocked : Unlocked c.start.state.world := by
            unfold Unlocked at unlocked ⊢
            rw [(callRan_entry_words (a := manager) head code).2.1 unlockedSlot]
            exact unlocked
          obtain ⟨e, rawExit, settledResult⟩ := Except.bind_eq_ok success
          have exitsUnlocked := (ih c smaller childEntry (Frame.finished_of_settlementCommits commits)
            childHashed).2 entersUnlocked e rawExit
          have keeps := (settle_world settledResult).2 manager (create_recipient_ne stepped code)
          unfold Unlocked at exitsUnlocked ⊢
          rw [keeps.tload_eq unlockedSlot]
          exact exitsUnlocked
        constructor
        · intro sp bytes gas sg world sub trail spawn success unlocked
          unfold nodeSpawn spawnOf bare at spawn
          dsimp only [Frame.Run.Node.head] at spawn
          cases spawn
          exact settled bytes gas sg world sub trail success unlocked
        · intro next resumes unlocked
          simp only [Frame.Run.Node.parentNext, Option.some.injEq] at resumes
          subst next
          change Unlocked state.world
          cases commits : Frame.settlementCommits f raw with
          | false =>
            unfold Unlocked tload at unlocked ⊢
            rw [(undo_world_all w f cr raw pc state head commits).1]
            exact unlocked
          | true =>
            obtain ⟨bytes, gas, sg, world, sub, trail, success⟩ := Frame.settlementCommits_iff.mp commits
            obtain ⟨res, result, resumedWorld⟩ := resumeCaller_ok_world returned
            rw [success] at result
            cases result
            rw [resumedWorld]
            exact settled bytes gas sg world sub trail success unlocked
    refine ⟨calls, ?_⟩
    intro initial e exited
    obtain ⟨last, atEnd, finishes⟩ := spine_last_finish F.run finished
    have lastMem := List.mem_of_getLast? atEnd
    have keptEnd := finishNode_managerKept_core facts lastMem finishes exited
    unfold Unlocked
    rw [keptEnd.tload_eq unlockedSlot]
    have callCases {w next : Frame.Run.Node} (onSpine : w ∈ Frame.Run.spine F.run)
        (resumes : w.parentNext = some next) (unlocked : Unlocked (nodeWorldN w))
        (plain : ∀ pc s, w.head = .next pc s → next.start.state = s → Unlocked (nodeWorldN next)) :
        Unlocked (nodeWorldN next) := by
      rcases parentNext_head resumes with ⟨pc, s, head, state⟩ | ⟨f, res, pc, s, head, _⟩ |
        ⟨f, cr, raw, pc, s, head, _⟩
      · exact plain pc s head state
      · exact (calls w onSpine (by simp only [IsCallNode, head, Frame.Run.Head.spawned?, Option.isSome_some])).2
          next resumes unlocked
      · exact (calls w onSpine (by simp only [IsCallNode, head, Frame.Run.Head.spawned?, Option.isSome_some])).2
          next resumes unlocked
    by_cases managerRecipient : F.start.context.recipient = manager
    · have running : RunsAs manager F.start.context = true := beq_iff_eq.mpr managerRecipient
      have frame : ManagerFrame F := ⟨running, facts.executes managerRecipient, facts.entered, facts.noStateGas⟩
      have spineApart : PreApart
          ((Frame.Run.spine F.run).filterMap (fun w => hashedAt? (bare w)) ++ constantPres) := by
        refine preApart_sub apart fun pre mem => ?_
        rcases List.mem_append.mp mem with produced | constant
        · obtain ⟨w, inSpine, produced⟩ := List.mem_filterMap.mp produced
          exact List.mem_append_left _ (List.mem_append_left _
            (spine_hashes_mem_seeds hashed running w inSpine pre produced))
        · exact List.mem_append_right _ constant
      refine managerFrame_finishUnlocked frame finished (facts.calldata.trans (by decide)) spineApart
        initial ?_ last lastMem finishes
      intro w onSpine ⟨op, opcode⟩ unlocked next resumes
      refine callCases onSpine resumes unlocked fun pc s head _ => ?_
      unfold nodeWorldN Unlocked tload at unlocked ⊢
      rw [parentNext_message_next_transient opcode head resumes]
      exact unlocked
    · refine spine_all_of_edges (P := Unlocked) initial (fun w onSpine next resumes unlocked => ?_)
        last lastMem
      refine callCases onSpine resumes unlocked fun pc s head state => ?_
      have other : w.start.context.recipient ≠ manager := by
        rw [spine_context F.run w onSpine]
        exact managerRecipient
      have kept := head_keeps manager w other (protected_of_code (facts.spineHasCode_core onSpine))
      unfold HeadKeeps at kept
      rw [head] at kept
      unfold nodeWorldN Unlocked
      rw [state, kept.tload_eq unlockedSlot]
      exact unlocked

/-- The calls before a segment start keep the manager unlocked, over seeds. -/
theorem seededSegment_priorUnlock {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {F n : Frame.Run.Node} {prev : Option Frame.Run.Node} (facts : FrameEntryFacts F)
    (finished : Frame.rawFinished F.exit = true) (hashed : HashedAmong S₀ (did F.run))
    (start : SegStartDone F prev n) : PriorCallsKeepUnlocked F prev n := by
  intro w before isCall
  have inSpine : w ∈ Frame.Run.spine F.run := by
    rcases before with ⟨earlier, eq, mem⟩ | ⟨_, rfl⟩
    · rw [eq]
      exact List.mem_append_left _ mem
    · exact start.mem
  exact (seededFrame_unlocked apart F facts finished hashed).1 w inSpine isCall

/-- If a manager frame resumes locked after a `callRan` node `m`, then `m` started locked, over
seeds (as `callRan_locked_back`). -/
theorem callRan_locked_back_seeded {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {F m u : Frame.Run.Node} (facts : FrameEntryFacts F)
    (finished : Frame.rawFinished F.exit = true) (hashed : HashedAmong S₀ (did F.run))
    (mMem : m ∈ Frame.Run.spine F.run) (ran : IsRanCall m = true)
    (resumes : m.parentNext = some u) (hLu : Locked (nodeWorldN u)) :
    Locked (nodeWorldN m) := by
  by_contra hUm
  have startU : SegStartDone F (some m) u := Or.inr (Or.inl ⟨m, rfl, mMem, ran, resumes⟩)
  have prior := seededSegment_priorUnlock apart facts finished hashed startU
  obtain ⟨P, hP⟩ := Blanc.Lift.Keys.spine_split_of_mem mMem
  have hPu : Frame.Run.spine F.run = (P ++ [m]) ++ Frame.Run.spine u.run := by
    rw [hP, Blanc.Lift.spine_of_parentNext_some resumes, List.append_assoc, List.singleton_append]
  have hUu := (prior m (Or.inl ⟨P ++ [m], hPu, List.mem_append_right _ (List.mem_singleton_self _)⟩)
    (isRanCall_isCallNode ran).1).2 u resumes hUm
  exact hUu hLu

/-! ## 6c. Top-level calls recorded anywhere -/

/-- **What the frame induction asks of a top-level call on entry**: its first state is an entered
one, its calldata is shorter than `2^63` bytes, and its recipient is in order. Every top-level call
of a block of a history enters so (`RootEntry.ofBlock`); so does one of a block in progress. -/
structure RootEntry (root : TopLevel.Execution) : Prop where
  entered : root.running.Entered
  calldata : root.running.context.calldata.length < 2 ^ 63
  recipient : RecipientOK root.running

/-- A top-level call that enters so, with the manager's code in place, starts with the entry facts
for walking its call tree. -/
theorem RootEntry.facts {root : TopLevel.Execution} (h : RootEntry root)
    (code : RootCodeAt root manager managerCode) :
    FrameEntryFacts ⟨root.running, root.outcome, root.run⟩ :=
  ⟨h.entered, code.noStateGas, h.calldata, h.recipient, code.entry, code.executes⟩

/-- A top-level call of a block of a history. -/
theorem RootEntry.ofBlock {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {root : TopLevel.Execution}
    (inBlock : root ∈ block.body.executions) : RootEntry root := by
  have member : root ∈ hist.executions := List.mem_flatMap_of_mem inHistory inBlock
  exact ⟨(hist.executions_run_entered root member).2,
    hist.executions_calldata_length_lt_two_pow_63 member, roots_recipientOK block root inBlock⟩

/-- Everything that happened in two stretches of execution, one after the other, happened in one
of them. -/
theorem mem_everywhere_append {item : Item} {xs ys : List Item} :
    item ∈ everywhere (xs ++ ys) ↔ item ∈ everywhere xs ∨ item ∈ everywhere ys := by
  induction xs with
  | nil => simp only [List.nil_append, everywhere, List.not_mem_nil, false_or]
  | cons head rest ih =>
    cases head with
    | step before =>
      simp only [List.cons_append, everywhere, List.mem_cons, ih, or_assoc]
    | call made inside after =>
      simp only [List.cons_append, everywhere, List.mem_cons, List.mem_append, ih, or_assoc]

/-- What a top-level call that succeeded did is everywhere in the call's own item. -/
theorem mem_everywhere_executionDid {root : TopLevel.Execution}
    (kept : succeeded root.settled = true) {item : Item}
    (seen : item ∈ everywhere (did root.run)) : item ∈ everywhere [executionDid root] := by
  simp only [executionDid, ite_eq_left kept, everywhere, List.append_nil]
  exact List.mem_cons_of_mem _ seen

/-! ## 7. A property at every call, along the calls that enclose it -/

/-- **The amount a call leaves computed and not posted**, in currency `c`: `Blanc.V4.pendingAmount`
read off a call of the call view. It is zero unless the caller's code runs as the manager and the
call is one of the three after-hooks that are handed an amount (`afterSwap`, `afterAddLiquidity`,
`afterRemoveLiquidity`). A top-level call has no caller and leaves nothing. -/
def callPending (c : Address) (made : Call) : Int :=
  match made.caller with
  | none => 0
  | some ctx =>
    let cd := made.message.context.calldata
    let key := calldataKey cd 1
    if RunsAs manager ctx = false then 0
    else
      let part (k : Nat) : Int := match key.side c with
        | some i => balanceDeltaPart (calldataWord cd k) i
        | none => 0
      if calldataSelector cd = selAfterSwap then part 9
      else if calldataSelector cd = selAfterAdd ∨ calldataSelector cd = selAfterRemove then part 10
      else 0

/-- The amount the solvency proofs carry at a manager's call site is the call's `callPending`. -/
theorem pendingOf_eq_callPending (c : Address) (ctx : CallContext) (sp : Spawn) (ranCode : Bool)
    (start : World) (result : Except Fault Frame.Result) :
    pendingOf c ctx (some sp) = callPending c ⟨some ctx, sp.child.message, ranCode, start, result⟩ :=
  rfl

/-- A call whose caller's code does not run as the manager leaves nothing unposted. -/
theorem callPending_of_not_manager {c : Address} {made : Call}
    (other : ∀ ctx, made.caller = some ctx → RunsAs manager ctx = false) : callPending c made = 0 := by
  rcases made with ⟨caller, message, ranCode, start, result⟩
  cases caller with
  | none => rfl
  | some ctx =>
    unfold callPending
    dsimp only
    rw [ite_eq_left (other ctx rfl)]

/-- A call that is none of the three after-hooks handed an amount leaves nothing unposted. -/
theorem callPending_of_selector {c : Address} {made : Call}
    (swap : calldataSelector made.message.context.calldata ≠ selAfterSwap)
    (add : calldataSelector made.message.context.calldata ≠ selAfterAdd)
    (remove : calldataSelector made.message.context.calldata ≠ selAfterRemove) :
    callPending c made = 0 := by
  rcases made with ⟨caller, message, ranCode, start, result⟩
  cases caller with
  | none => rfl
  | some ctx =>
    unfold callPending
    dsimp only at swap add remove ⊢
    rw [ite_eq_right swap, ite_eq_right (not_or.mpr ⟨add, remove⟩), ite_self]

/-- **A property at every call that ran code, along the calls that enclose it.** Following what
code did with a running amount `U`: a call `made` is read with `U + pend made`, and so is
everything its own code did; what follows the call is read with `U` again. With
`pend = callPending c` the amount at a call is the sum of what the after-hook calls enclosing it,
itself included, leave unposted in currency `c`, on top of the amount the list starts with.

The property is asked of a call whether or not the call succeeded: it speaks of the world the call
starts in. In what code did (`did`) the calls that enclose a listed call all succeeded. -/
def AlongCalls (P : Int → Call → Prop) (pend : Call → Int) : Int → List Item → Prop
  | _, [] => True
  | U, .step _ :: rest => AlongCalls P pend U rest
  | U, .call made inside _ :: rest =>
    (made.ranCode = true → P (U + pend made) made) ∧
      AlongCalls P pend (U + pend made) inside ∧ AlongCalls P pend U rest

theorem alongCalls_nil {P : Int → Call → Prop} {pend : Call → Int} {U : Int} :
    AlongCalls P pend U [] := by
  rw [AlongCalls]
  exact True.intro

theorem alongCalls_step {P : Int → Call → Prop} {pend : Call → Int} {U : Int} {b : Frame.Running}
    {rest : List Item} (h : AlongCalls P pend U rest) : AlongCalls P pend U (.step b :: rest) := by
  rw [AlongCalls]
  exact h

/-- A call is read with the amount `V` its own `pend` raises `U` to. -/
theorem alongCalls_call {P : Int → Call → Prop} {pend : Call → Int} {U V : Int} {made : Call}
    {inside : List Item} {after : World} {rest : List Item} (hV : U + pend made = V)
    (hc : made.ranCode = true → P V made)
    (hi : AlongCalls P pend V inside) (hr : AlongCalls P pend U rest) :
    AlongCalls P pend U (.call made inside after :: rest) := by
  subst hV
  rw [AlongCalls]
  exact ⟨hc, hi, hr⟩

theorem alongCalls_append {P : Int → Call → Prop} {pend : Call → Int} {U : Int} {xs ys : List Item}
    (hx : AlongCalls P pend U xs) (hy : AlongCalls P pend U ys) : AlongCalls P pend U (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons item rest ih =>
    cases item with
    | step b =>
      rw [AlongCalls] at hx
      rw [List.cons_append, AlongCalls]
      exact ih hx
    | call made inside after =>
      rw [AlongCalls] at hx
      rw [List.cons_append, AlongCalls]
      exact ⟨hx.1, hx.2.1, ih hx.2.2⟩

/-- **Into a call listed directly**: the call is read with `U + pend made`, and so is what its
code did. -/
theorem AlongCalls.of_mem {P : Int → Call → Prop} {pend : Call → Int} {U : Int} {items : List Item}
    (h : AlongCalls P pend U items) {made : Call} {inside : List Item} {after : World}
    (mem : Item.call made inside after ∈ items) :
    (made.ranCode = true → P (U + pend made) made) ∧
      AlongCalls P pend (U + pend made) inside := by
  induction items with
  | nil => cases mem
  | cons item rest ih =>
    cases item with
    | step b =>
      rw [AlongCalls] at h
      rcases List.mem_cons.mp mem with eq | mem
      · cases eq
      · exact ih h mem
    | call made' inside' after' =>
      rw [AlongCalls] at h
      rcases List.mem_cons.mp mem with eq | mem
      · cases eq
        exact ⟨h.1, h.2.1⟩
      · exact ih h.2.2 mem

/-- **At a call anywhere inside**, nested calls included: the call is read with some amount, and
so is what its code did. -/
theorem AlongCalls.of_mem_everywhere {P : Int → Call → Prop} {pend : Call → Int} :
    ∀ (items : List Item) (U : Int), AlongCalls P pend U items →
      ∀ (made : Call) (inside : List Item) (after : World),
        Item.call made inside after ∈ everywhere items →
        ∃ V, (made.ranCode = true → P V made) ∧
          AlongCalls P pend V inside
  | [], _, _, _, _, _, mem => by
    rw [everywhere] at mem
    cases mem
  | .step b :: rest, U, h, made, inside, after, mem => by
    rw [AlongCalls] at h
    rw [everywhere] at mem
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
    · exact AlongCalls.of_mem_everywhere rest U h made inside after mem
  | .call made' inside' after' :: rest, U, h, made, inside, after, mem => by
    rw [AlongCalls] at h
    rw [everywhere] at mem
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
      exact ⟨_, h.1, h.2.1⟩
    · rcases List.mem_append.mp mem with mem | mem
      · exact AlongCalls.of_mem_everywhere inside' _ h.2.1 made inside after mem
      · exact AlongCalls.of_mem_everywhere rest U h.2.2 made inside after mem

end Blanc.V4.Headline

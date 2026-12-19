import Blanc.Composition.Uniswap.V4.Proof.WithdrawalTransferPost
import Blanc.Uniswap.V4.Proof.SolvencyInProgressCall

/-!
# The count of open deltas across a call that returns the deltas

A take's transfer is a call to outside code made while the manager is unlocked. The withdrawal's
headline asks of it that every delta in the manager is, where it returns, as it was where it
started (`ReturnsWithin`, `Headline/Withdrawal.lean`). Inside the call that code may call the
manager and settle up, so the manager's transient words are not kept. The take tail still asks
that the count of open deltas (`deltaCount`, the transient word `NonzeroDeltaCount`) is the same
at the transfer's two ends. This module proves it.

The count is not a function of the deltas the statement names: it counts every nonzero delta
word. But each segment of a manager frame moves it, modulo `2^256`, by the change in the number of
nonzero tracked delta words (`SegmentEffectStatic.count`), and code of other accounts cannot write
the manager's words. So the difference between the count and the number of nonzero tracked deltas
is the same at both ends of any finished frame, over fixed seeds that hold what the manager hashed
inside it. With every delta equal at the two ends the number of nonzero tracked deltas is equal,
so the count is equal modulo `2^256`, and both counts are words.

The segment rules ask for a ghost related to the world at each segment's start (`RelOn`), so the
induction carries one, and returns one at the call's end.

* `CountBooks S d w`: the count less the number of nonzero tracked deltas is `d` modulo `2^256`,
  and some ghost is related to the world.
* `seededFrame_books`: a finished frame keeps `CountBooks` from its entry to its exit. It is
  `seededFrame_ether`'s induction without the balance: no premise on ether or on a token.
* `reachedOutside_books`: `CountBooks` at a place reached with no frame of the manager in progress
  on the way (`ReachedOutside`), from where the walk starts. It is `reachedOutside_ether` without
  the balance.
* `nonzeroDeltas_of_delta_eq`: worlds with equal deltas have equally many nonzero tracked deltas.
* `call_books_kept`, `callDone_books_kept`: a call that returns in success keeps `CountBooks`.
* `CountBooks.count_eq`, `call_count_kept`, `callDone_count_kept`: a call that returns in success
  with every delta as at its checkpoint returns the count as at its checkpoint, and a related
  ghost.
* `Lp.takeTransferReturn_count`, `Lp.take_count_post`: the same for a take's transfer, in the take
  tail's forms.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PoolManager

open Classical

/-! ## 1. Equal deltas, equal words at zero -/

/-- A delta that is zero has a zero word: the word is below `2^256`, and only zero wraps to
zero. -/
theorem tload_eq_zero_of_delta {w : World} {a c : Address} (h : delta w a c = 0) :
    tload manager w (hashSlot (deltaPre a c) 0) = 0 := by
  have hlt := tload_lt manager w (hashSlot (deltaPre a c) 0)
  unfold delta Blanc.CL.wrapI at h
  rw [show (256 : Nat) - 1 = 255 from rfl] at h
  split at h <;> omega

/-- **Worlds with equal deltas have equally many nonzero tracked deltas.** Every tracked delta
preimage is `a ‖ c` for two addresses, and a delta is zero exactly when its word is. -/
theorem nonzeroDeltas_of_delta_eq {S : List Bytes} {w w' : World}
    (deltas : ∀ a c, delta w' a c = delta w a c) : nonzeroDeltas S w' = nonzeroDeltas S w := by
  unfold nonzeroDeltas
  refine congrArg List.length (List.filter_congr fun x hx => ?_)
  obtain ⟨-, -, shape⟩ := mem_deltaPresOf_iff.mp hx
  have same : tload manager w' (hashSlot (deltaPre (wordAddr (wordAt x 0)) (wordAddr (wordAt x 1))) 0) = 0 ↔
      tload manager w (hashSlot (deltaPre (wordAddr (wordAt x 0)) (wordAddr (wordAt x 1))) 0) = 0 :=
    ⟨fun h => tload_eq_zero_of_delta ((deltas _ _).symm.trans (delta_eq_zero_of_tload h)),
      fun h => tload_eq_zero_of_delta ((deltas _ _).trans (delta_eq_zero_of_tload h))⟩
  rw [shape] at same
  exact decide_eq_decide.mpr (not_congr same)

/-! ## 2. The count against the tracked deltas, with the pool books -/

/-- **The count is off the number of nonzero tracked deltas by `d`, and the pools are booked.**
Modulo `2^256`, the count of open deltas less the number of nonzero delta words tracked by `S` is
`d`; and some ghost is related to the world over `S`. Where the solvency invariant holds `d` is
zero (`LockFactsOn.count`); this form asks nothing of `d`, so it can start at any world. -/
structure CountBooks (S : List Bytes) (d : Int) (w : World) : Prop where
  /-- The count less the number of nonzero tracked deltas, modulo `2^256`. -/
  count : ((deltaCount w : Int) - (nonzeroDeltas S w : Int)) % 2 ^ 256 = d
  /-- A ghost related to the world. -/
  books : ∃ G, RelOn S w G

/-- It reads the manager's words only. -/
theorem CountBooks.of_words {S : List Bytes} {d : Int} {w w' : World} (h : CountBooks S d w)
    (hw : WordsEq w w') : CountBooks S d w' where
  count := by rw [deltaCount_words hw, nonzeroDeltas_words hw]; exact h.count
  books := h.books.elim fun G hG => ⟨G, relOn_words hw hG⟩

/-- **A segment of a manager frame keeps it**, over seeds that hold what the segment hashes: the
count moves by the change in the number of nonzero tracked deltas (`SegmentEffectStatic.count`). -/
theorem CountBooks.of_segment {F n m : Frame.Run.Node} {S : List Bytes} {d : Int}
    {prev : Option Frame.Run.Node} {G G' : Ghost} (h : CountBooks S d (nodeWorldN n))
    (tracked : ∀ x ∈ segPreN n m, x ∈ S) (eff : SegmentEffectStatic F S prev n m G G')
    (books : RelOn S (nodeWorldN m) G') : CountBooks S d (nodeWorldN m) where
  count := by
    have hcount := eff.count
    rw [nonzeroDeltas_congr (mem_fixed_append_segPreN tracked)] at hcount
    have h0 := h.count
    omega
  books := ⟨G', books⟩

/-! ## 3. Across a finished frame -/

private theorem nonManager_spine_books {S₀ listed : List Bytes} {d : Int} {F : Frame.Run.Node}
    (facts : FrameEntryFacts F) (other : F.start.context.recipient ≠ manager)
    (retained : ∀ item ∈ everywhere (did F.run), ∀ pre, managerHash? item = some pre → pre ∈ S₀)
    (descend : ∀ ch : Frame.Run.Node, Frame.Run.Node.lt ch F → FrameEntryFacts ch →
      Frame.rawFinished ch.exit = true →
      (∀ item ∈ everywhere (did ch.run), ∀ pre, managerHash? item = some pre → pre ∈ S₀) →
      CountBooks (S₀ ++ listed) d ch.start.state.world →
      ∀ bytes st, ch.exit = .ok (.finished bytes st) →
        CountBooks (S₀ ++ listed) d st.world ∧
          KeepsPoolPrices (S₀ ++ listed) ch.start.state.world st.world) :
    ∀ (len : Nat) (n : Frame.Run.Node),
      (Frame.Run.spine n.run).length = len →
      n ∈ Frame.Run.spine F.run → Frame.rawFinished n.exit = true →
      CountBooks (S₀ ++ listed) d (nodeWorldN n) →
      ∀ bytes st, n.exit = .ok (.finished bytes st) →
        CountBooks (S₀ ++ listed) d st.world ∧
          KeepsPoolPrices (S₀ ++ listed) (nodeWorldN n) st.world := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro n hlen nMem nFin hbooks
    have nCode := facts.spineHasCode_core nMem
    have nOther : n.start.context.recipient ≠ manager := by
      rw [spine_context F.run n nMem]
      exact other
    rcases n with ⟨r, out, run⟩
    cases run with
    | halt hs =>
      let n₀ : Frame.Run.Node := ⟨r, out, .halt hs⟩
      intro bytes st hex
      cases hex
      have hfin_node : IsFinishNode n₀ = true := rfl
      obtain ⟨_, eqExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F n₀).mpr nMem
      have kept := finishNode_managerKept_core facts nMem hfin_node eqExit.symm
      exact ⟨hbooks.of_words (.of_kept kept), keepsPoolPrices_of_sload kept.sload_eq⟩
    | callDoneEnd hs hen hres | callRanEnd hs hen _ hres =>
      change Frame.rawFinished _ = true at nFin
      rw [resumeCaller_error_raw hres] at nFin
      cases nFin
    | @next _ pc state _ hs rest =>
      let n₀ : Frame.Run.Node := ⟨r, out, .next hs rest⟩
      let n₁ : Frame.Run.Node := ⟨_, out, rest⟩
      have hnext : n₀.parentNext = some n₁ := rfl
      have hlen₁ : (Frame.Run.spine n₁.run).length < len := by
        rw [← hlen, Blanc.Lift.spine_of_parentNext_some hnext, List.length_cons]
        exact Nat.lt_succ_self _
      have n₁Mem : n₁ ∈ Frame.Run.spine F.run :=
        mem_spine_trans nMem (by
          rw [Blanc.Lift.spine_of_parentNext_some hnext]
          exact List.mem_cons_of_mem _ (Blanc.Lift.spine_self_mem n₁))
      have hkept : AccountKept manager r.state.world n₁.start.state.world :=
        head_keeps manager n₀ nOther (protected_of_code nCode)
      have hbooks₁ : CountBooks (S₀ ++ listed) d (nodeWorldN n₁) :=
        hbooks.of_words (.of_kept hkept)
      have g1 := ih _ hlen₁ n₁ rfl n₁Mem nFin hbooks₁
      intro bytes st hex
      obtain ⟨g1e, g1p⟩ := g1 bytes st hex
      exact ⟨g1e, keepsPoolPrices_trans (keepsPoolPrices_of_sload hkept.sload_eq) g1p⟩
    | @callDone _ child pending pc result state _ hs hen hres rest =>
      let n₀ : Frame.Run.Node := ⟨r, out, .callDone hs hen hres rest⟩
      let n₁ : Frame.Run.Node := ⟨_, out, rest⟩
      have hnext : n₀.parentNext = some n₁ := rfl
      have hlen₁ : (Frame.Run.spine n₁.run).length < len := by
        rw [← hlen, Blanc.Lift.spine_of_parentNext_some hnext, List.length_cons]
        exact Nat.lt_succ_self _
      have n₁Mem : n₁ ∈ Frame.Run.spine F.run :=
        mem_spine_trans nMem (by
          rw [Blanc.Lift.spine_of_parentNext_some hnext]
          exact List.mem_cons_of_mem _ (Blanc.Lift.spine_self_mem n₁))
      have hkept : AccountKept manager r.state.world state.world :=
        parentNext_done_keeps (n := n₀) rfl rfl (protected_of_code nCode)
      have hbooks₁ : CountBooks (S₀ ++ listed) d (nodeWorldN n₁) :=
        hbooks.of_words (.of_kept hkept)
      have g1 := ih _ hlen₁ n₁ rfl n₁Mem nFin hbooks₁
      intro bytes st hex
      obtain ⟨g1e, g1p⟩ := g1 bytes st hex
      exact ⟨g1e, keepsPoolPrices_trans (keepsPoolPrices_of_sload hkept.sload_eq) g1p⟩
    | @callRan _ child pending pc cr raw state _ hs hen childRun hres rest =>
      let n₀ : Frame.Run.Node := ⟨r, out, .callRan hs hen childRun hres rest⟩
      let n₁ : Frame.Run.Node := ⟨_, out, rest⟩
      let ch : Frame.Run.Node := ⟨cr, raw, childRun⟩
      have hnext : n₀.parentNext = some n₁ := rfl
      have hhead : n₀.head = .callRan child cr raw pc state := rfl
      have hlen₁ : (Frame.Run.spine n₁.run).length < len := by
        rw [← hlen, Blanc.Lift.spine_of_parentNext_some hnext, List.length_cons]
        exact Nat.lt_succ_self _
      have n₁Mem : n₁ ∈ Frame.Run.spine F.run :=
        mem_spine_trans nMem (by
          rw [Blanc.Lift.spine_of_parentNext_some hnext]
          exact List.mem_cons_of_mem _ (Blanc.Lift.spine_self_mem n₁))
      have entry := callRan_entry_words (a := manager) hhead nCode
      have hstart : CountBooks (S₀ ++ listed) d cr.state.world :=
        hbooks.of_words ⟨entry.1, entry.2.1⟩
      have hafter : CountBooks (S₀ ++ listed) d state.world ∧
          KeepsPoolPrices (S₀ ++ listed) r.state.world state.world := by
        by_cases hsucc : succeeded (raw >>= settle child) = true
        · have hcom : Frame.settlementCommits child raw = true := by
            rw [← succeeded_settle]; exact hsucc
          have chFin := Frame.finished_of_settlementCommits hcom
          obtain ⟨bytes, st, rfl⟩ := finished_form chFin
          have smaller : Frame.Run.Node.lt ch F := by
            have childOf : Frame.Run.Node.Sub ch n₀ := List.mem_cons_self
            by_cases same : n₀ = F
            · exact .single (same ▸ childOf)
            · exact Relation.TransGen.trans (.single childOf)
                (((Frame.Run.Node.prefix_iff_mem_spine F n₀).mpr nMem).lt same)
          have chRetained : ∀ item ∈ everywhere (did childRun), ∀ pre,
              managerHash? item = some pre → pre ∈ S₀ := by
            intro item seen
            exact retained _ (everywhere_of_spine F.run nMem item
              (everywhere_of_keptChild hs hen childRun hres rest hsucc item seen))
          obtain ⟨c1e, c1p⟩ := descend ch smaller (facts.childAt nMem childRun hs hen) chFin
            chRetained hstart bytes st rfl
          have hret := (return_keeps manager n₀ child cr _ pc state hhead).1 _ rfl hcom
            (create_recipient_ne hs nCode)
          exact ⟨c1e.of_words (.of_kept hret),
            keepsPoolPrices_trans (keepsPoolPrices_of_sload entry.1)
              (keepsPoolPrices_trans c1p (keepsPoolPrices_of_sload hret.sload_eq))⟩
        · have hcom : Frame.settlementCommits child raw = false := by
            rw [← succeeded_settle]; exact Bool.eq_false_iff.mpr hsucc
          obtain ⟨htr, hall⟩ := undo_world_all n₀ child cr raw pc state hhead hcom
          have hwords : WordsEq r.state.world state.world :=
            ⟨fun k => by unfold sload; rw [(hall manager).1], fun k => by unfold tload; rw [htr]⟩
          exact ⟨hbooks.of_words hwords, keepsPoolPrices_of_sload hwords.1⟩
      obtain ⟨hbooks₁, hpr⟩ := hafter
      have g1 := ih _ hlen₁ n₁ rfl n₁Mem nFin hbooks₁
      intro bytes st hex
      obtain ⟨g1e, g1p⟩ := g1 bytes st hex
      exact ⟨g1e, keepsPoolPrices_trans hpr g1p⟩

private theorem manager_spine_books {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {d : Int} {F : Frame.Run.Node}
    (facts : FrameEntryFacts F) (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true)
    (retained : ∀ item ∈ everywhere (did F.run), ∀ pre, managerHash? item = some pre → pre ∈ S₀)
    (descend : ∀ ch : Frame.Run.Node, Frame.Run.Node.lt ch F → FrameEntryFacts ch →
      Frame.rawFinished ch.exit = true →
      (∀ item ∈ everywhere (did ch.run), ∀ pre, managerHash? item = some pre → pre ∈ S₀) →
      CountBooks (S₀ ++ listed) d ch.start.state.world →
      ∀ bytes st, ch.exit = .ok (.finished bytes st) →
        CountBooks (S₀ ++ listed) d st.world ∧
          KeepsPoolPrices (S₀ ++ listed) ch.start.state.world st.world) :
    ∀ (len : Nat) (n : Frame.Run.Node) (prev : Option Frame.Run.Node),
      (Frame.Run.spine n.run).length = len →
      SegStartDone F prev n →
      CountBooks (S₀ ++ listed) d (nodeWorldN n) →
      KeepsPoolPrices (S₀ ++ listed) F.start.state.world (nodeWorldN n) →
      (∀ prevX x, SegStartDone F prevX x → n ∈ Frame.Run.spine x.run →
        ∃ G, KeepsPoolPrices (S₀ ++ listed) F.start.state.world (nodeWorldN x) ∧
          RelOn (S₀ ++ listed) (nodeWorldN x) G) →
      ∀ bytes st, F.exit = .ok (.finished bytes st) →
        CountBooks (S₀ ++ listed) d st.world ∧
          KeepsPoolPrices (S₀ ++ listed) F.start.state.world st.world := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ihSeg =>
    intro n prev hlen start hbooksN hPriceN carried
    obtain ⟨Gn, hrelN⟩ := hbooksN.books
    obtain ⟨m, endAt⟩ := retainedSegment_hasEnd finished start
    have priorStarts : PriorStartsRelated F n :=
      priorStartsRelated_of_fixedBooks
        (fun _ => priorFrameHashes_of_seeds retained frame.runsAs listed)
        (fun prevX x startX reaches => by
          obtain ⟨GX, priceX, booksX⟩ := carried prevX x startX reaches
          exact ⟨GX, priceX _, booksX⟩)
    have priorUnlock := seededSegment_priorUnlock apart facts finished retained start
    obtain ⟨Gm, hrelM, eff⟩ := seededSegment_poolBooks apart retained frame finished
      (allStaticProtectedKept F) facts.frameSized_core start endAt priorUnlock
      (hPriceN _) priorStarts facts.recipient (facts.spineHasCode_core start.mem) hrelN
    have htracked : ∀ x ∈ segPreN n m, x ∈ S₀ ++ listed :=
      segPreN_mem_seeds retained frame.runsAs start
    have hbooksM : CountBooks (S₀ ++ listed) d (nodeWorldN m) :=
      hbooksN.of_segment htracked eff hrelM
    have hPriceM : KeepsPoolPrices (S₀ ++ listed) F.start.state.world (nodeWorldN m) :=
      fun key hkey hnz => eff.priceKept key hkey (hPriceN key hkey hnz)
    have mMem : m ∈ Frame.Run.spine F.run := mem_spine_trans start.mem endAt.1
    by_cases call : IsCallNode m = true
    · obtain ⟨u, startU, advance, smaller⟩ := retainedSegment_nextStart finished start endAt call
      rcases advance with ⟨hum, done⟩ | ⟨resumes, ran⟩
      · subst u
        have nextCarried : ∀ prevX x, SegStartDone F prevX x → m ∈ Frame.Run.spine x.run →
            ∃ G, KeepsPoolPrices (S₀ ++ listed) F.start.state.world (nodeWorldN x) ∧
              RelOn (S₀ ++ listed) (nodeWorldN x) G := by
          intro prevX x startX reaches
          rcases retainedSegment_priorStart start endAt (Or.inl ⟨rfl, done⟩) startX reaches with
            before | rfl
          · exact carried prevX x startX before
          · exact ⟨Gm, hPriceM, hrelM⟩
        exact ihSeg _ (hlen ▸ smaller) m (some m) rfl startU hbooksM hPriceM nextCarried
      · have mCode := facts.spineHasCode_core mMem
        rcases m with ⟨rm, outm, runm⟩
        cases runm with
        | halt | next | callDone | callDoneEnd | callRanEnd => cases ran
        | @callRan _ child pending pc cr raw state _ hs hen childRun hres rest =>
          let m₀ : Frame.Run.Node := ⟨rm, outm, .callRan hs hen childRun hres rest⟩
          let ch : Frame.Run.Node := ⟨cr, raw, childRun⟩
          simp only [Frame.Run.Node.parentNext, Option.some.injEq] at resumes
          subst u
          let u₀ : Frame.Run.Node := ⟨_, outm, rest⟩
          have hhead : m₀.head = .callRan child cr raw pc state := rfl
          have entry := callRan_entry_words (a := manager) hhead mCode
          have hstart : CountBooks (S₀ ++ listed) d cr.state.world :=
            hbooksM.of_words ⟨entry.1, entry.2.1⟩
          have hafter : CountBooks (S₀ ++ listed) d state.world ∧
              KeepsPoolPrices (S₀ ++ listed) rm.state.world state.world := by
            by_cases hsucc : succeeded (raw >>= settle child) = true
            · have hcom : Frame.settlementCommits child raw = true := by
                rw [← succeeded_settle]; exact hsucc
              have chFin := Frame.finished_of_settlementCommits hcom
              obtain ⟨bytes, st, rfl⟩ := finished_form chFin
              have smallerCh : Frame.Run.Node.lt ch F := by
                have childOf : Frame.Run.Node.Sub ch m₀ := List.mem_cons_self
                by_cases same : m₀ = F
                · exact .single (same ▸ childOf)
                · exact Relation.TransGen.trans (.single childOf)
                    (((Frame.Run.Node.prefix_iff_mem_spine F m₀).mpr mMem).lt same)
              have chRetained : ∀ item ∈ everywhere (did childRun), ∀ pre,
                  managerHash? item = some pre → pre ∈ S₀ := by
                intro item seen
                exact retained _ (everywhere_of_spine F.run mMem item
                  (everywhere_of_keptChild hs hen childRun hres rest hsucc item seen))
              obtain ⟨c1e, c1p⟩ := descend ch smallerCh (facts.childAt mMem childRun hs hen)
                chFin chRetained hstart bytes st rfl
              have hret := (return_keeps manager m₀ child cr _ pc state hhead).1 _ rfl hcom
                (create_recipient_ne hs mCode)
              exact ⟨c1e.of_words (.of_kept hret),
                keepsPoolPrices_trans (keepsPoolPrices_of_sload entry.1)
                  (keepsPoolPrices_trans c1p (keepsPoolPrices_of_sload hret.sload_eq))⟩
            · have hcom : Frame.settlementCommits child raw = false := by
                rw [← succeeded_settle]; exact Bool.eq_false_iff.mpr hsucc
              obtain ⟨htr, hall⟩ := undo_world_all m₀ child cr raw pc state hhead hcom
              have hwords : WordsEq rm.state.world state.world :=
                ⟨fun k => by unfold sload; rw [(hall manager).1],
                  fun k => by unfold tload; rw [htr]⟩
              exact ⟨hbooksM.of_words hwords, keepsPoolPrices_of_sload hwords.1⟩
          obtain ⟨hbooksRes, hprM⟩ := hafter
          have hPriceU : KeepsPoolPrices (S₀ ++ listed) F.start.state.world (nodeWorldN u₀) :=
            keepsPoolPrices_trans hPriceM hprM
          have nextCarried : ∀ prevX x, SegStartDone F prevX x → u₀ ∈ Frame.Run.spine x.run →
              ∃ G, KeepsPoolPrices (S₀ ++ listed) F.start.state.world (nodeWorldN x) ∧
                RelOn (S₀ ++ listed) (nodeWorldN x) G := by
            intro prevX x startX reaches
            rcases retainedSegment_priorStart start endAt (Or.inr ⟨rfl, ran⟩) startX reaches with
              before | rfl
            · exact carried prevX x startX before
            · obtain ⟨GU, hrelU⟩ := hbooksRes.books
              exact ⟨GU, hPriceU, hrelU⟩
          exact ihSeg _ (hlen ▸ smaller) u₀ (some m₀) rfl startU hbooksRes hPriceU nextCarried
    · have hfinM : IsFinishNode m = true := by
        have h := endAt.2.1
        rw [Bool.eq_false_iff.mpr call, Bool.false_or] at h
        exact h
      intro bytes st hex
      have kept := finishNode_managerKept_core facts mMem hfinM hex
      exact ⟨hbooksM.of_words (.of_kept kept),
        keepsPoolPrices_trans hPriceM (keepsPoolPrices_of_sload kept.sload_eq)⟩

/-- **A finished frame keeps the count's offset and the pool books, over seeds.** For a finished
frame whose manager hashes are among the seeds `S₀` (`HashedAmong`), wherever it ran and whichever
account it runs as: entered where the count is off the number of nonzero tracked deltas by `d` and
a ghost is related to the world, it exits where the same holds, with the same `d`. Nothing is
asked of ether or of a token, and nothing of `d`: the manager may be unlocked at the entry. -/
theorem seededFrame_books {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {d : Int} :
    ∀ F : Frame.Run.Node, FrameEntryFacts F → Frame.rawFinished F.exit = true →
      HashedAmong S₀ (did F.run) →
      CountBooks (S₀ ++ listed) d F.start.state.world →
      ∀ bytes st, F.exit = .ok (.finished bytes st) →
        CountBooks (S₀ ++ listed) d st.world ∧
          KeepsPoolPrices (S₀ ++ listed) F.start.state.world st.world := by
  intro F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
    intro facts finished retained hbooks
    by_cases asManager : F.start.context.recipient = manager
    · have runsAs : RunsAs manager F.start.context = true := beq_iff_eq.mpr asManager
      have frame : ManagerFrame F :=
        ⟨runsAs, facts.executes asManager, facts.entered, facts.noStateGas⟩
      refine manager_spine_books apart facts frame finished retained ih _ F none rfl
        (Or.inl ⟨rfl, rfl⟩) hbooks (fun _ _ h => h) ?_
      intro prevX x startX reaches
      have same := spine_mem_antisymm startX.mem reaches
      subst x
      obtain ⟨G₀, hrel₀⟩ := hbooks.books
      exact ⟨G₀, fun _ _ h => h, hrel₀⟩
    · exact nonManager_spine_books facts asManager retained ih _ F rfl
        (Blanc.Lift.spine_self_mem F) finished hbooks

/-! ## 4. Along frames in progress -/

/-- **`CountBooks` at a place reached with no frame of the manager in progress on the way.** The
walk starts at a node `F` of a frame that entered as `FrameEntryFacts` says, where `CountBooks`
holds; the seeds hold what the manager hashed in what stood before the place. Then `CountBooks`
holds at the place, with the same `d`. Nothing is asked of how the frames in progress end, and
frames of the manager may be in progress around `F`: the walk reads only `F`'s frame and what it
calls. It is `reachedOutside_ether` without the balance. -/
theorem reachedOutside_books {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {d : Int}
    {F n : Frame.Run.Node} {before : List Item} (reached : ReachedOutside manager F before n) :
    ∀ G : Frame.Run.Node, FrameEntryFacts G → F ∈ Frame.Run.spine G.run →
      HashedAmong S₀ before →
      CountBooks (S₀ ++ listed) d (nodeWorldN F) → CountBooks (S₀ ++ listed) d (nodeWorldN n) := by
  induction reached with
  | here n => exact fun _ _ _ _ covered => covered
  | @next n resumed m before other resumes rest ih =>
    intro G facts inSpine hashed covered
    have code := facts.spineHasCode_core inSpine
    have resumedIn := resumed_mem_spine inSpine resumes
    have hashedHead : ∀ item ∈ everywhere (headItems n), ∀ pre,
        managerHash? item = some pre → pre ∈ S₀ :=
      fun item seen => hashed item (mem_everywhere_append.mpr (Or.inl seen))
    have hashedRest : HashedAmong S₀ before :=
      fun item seen => hashed item (mem_everywhere_append.mpr (Or.inr seen))
    rcases n with ⟨r, out, run⟩
    cases run with
    | halt hs => cases resumes
    | callDoneEnd hs hen hres => cases resumes
    | callRanEnd hs hen child hres => cases resumes
    | @next _ pc state _ hs tail =>
      obtain rfl : (⟨_, out, tail⟩ : Frame.Run.Node) = resumed := Option.some.inj resumes
      have kept : AccountKept manager r.state.world state.world :=
        head_keeps manager ⟨r, out, .next hs tail⟩ other (protected_of_code code)
      exact ih G facts resumedIn hashedRest (covered.of_words (.of_kept kept))
    | @callDone _ child pending pc result state _ hs hen hres tail =>
      obtain rfl : (⟨_, out, tail⟩ : Frame.Run.Node) = resumed := Option.some.inj resumes
      have kept : AccountKept manager r.state.world state.world :=
        parentNext_done_keeps (n := ⟨r, out, .callDone hs hen hres tail⟩) rfl rfl
          (protected_of_code code)
      exact ih G facts resumedIn hashedRest (covered.of_words (.of_kept kept))
    | @callRan _ child pending pc cr raw state _ hs hen childRun hres tail =>
      obtain rfl : (⟨_, out, tail⟩ : Frame.Run.Node) = resumed := Option.some.inj resumes
      have head : (⟨r, out, .callRan hs hen childRun hres tail⟩ : Frame.Run.Node).head =
          .callRan child cr raw pc state := rfl
      have entry := spawn_entry_words (a := manager) hs hen code
      have atStart : CountBooks (S₀ ++ listed) d cr.state.world :=
        covered.of_words ⟨entry.1, entry.2.1⟩
      by_cases kept : succeeded (raw >>= settle child) = true
      · have commits : Frame.settlementCommits child raw = true := by
          rw [← succeeded_settle]; exact kept
        have finished := Frame.finished_of_settlementCommits commits
        have childHashed : HashedAmong S₀ (did childRun) := by
          intro item seen
          refine hashedHead item ?_
          change item ∈ everywhere [Item.step r, Item.call ⟨some r.context, child.message, true,
            cr.state.world, raw >>= settle child⟩
            (if succeeded (raw >>= settle child) then did childRun else []) state.world]
          rw [ite_eq_left kept, everywhere, everywhere]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ seen))
        obtain ⟨bytes, st, rfl⟩ := finished_form finished
        obtain ⟨atEnd, -⟩ := seededFrame_books apart ⟨cr, _, childRun⟩
          (facts.childAt inSpine childRun hs hen) finished childHashed atStart bytes st rfl
        have returned : AccountKept manager st.world state.world :=
          (return_keeps manager ⟨r, out, .callRan hs hen childRun hres tail⟩ child cr _ pc state
            head).1 _ rfl commits (create_recipient_ne hs code)
        exact ih G facts resumedIn hashedRest (atEnd.of_words (.of_kept returned))
      · have commits : Frame.settlementCommits child raw = false := by
          rw [← succeeded_settle]; exact Bool.eq_false_iff.mpr kept
        obtain ⟨transientKept, accounts⟩ := undo_world_all
          ⟨r, out, .callRan hs hen childRun hres tail⟩ child cr raw pc state head commits
        have words : WordsEq r.state.world state.world :=
          ⟨fun k => by unfold sload; rw [(accounts manager).1],
            fun k => by unfold tload; rw [transientKept]⟩
        exact ih G facts resumedIn hashedRest (covered.of_words words)
  | @enter n callee m before other enters rest ih =>
    intro G facts inSpine hashed covered
    have code := facts.spineHasCode_core inSpine
    obtain ⟨calleeFacts, -, f, p, pc, hs, hen⟩ := facts.enteredNode inSpine enters
    have entry := spawn_entry_words (a := manager) hs hen code
    exact ih callee calleeFacts (Blanc.Lift.spine_self_mem callee)
      (fun item seen => hashed item (by rw [everywhere]; exact List.mem_cons_of_mem _ seen))
      (covered.of_words ⟨entry.1, entry.2.1⟩)

/-! ## 5. Across a call that returns the deltas -/

/-- **A call that ran code and returned in success keeps `CountBooks`.** A child frame spawned
where the manager is protected, that ran code and settled in success: if the frame entered as
`FrameEntryFacts` says and the seeds hold what the manager hashed inside it, the world it returns
has `CountBooks` as its checkpoint has it, with the same `d`. The callee may be any account, the
manager included, and the calls inside may run the manager's code. -/
theorem call_books_kept {S₀ listed : List Bytes} (apart : PreApart (S₀ ++ listed ++ constantPres))
    {d : Int} {child : Frame} {running : Frame.Running} {raw : Frame.Exit} {out : Bytes}
    {gas : Nat} {meters : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (prot : child.checkpoint.world.state.Protected manager)
    (callee : child.message.kind = .call ∨ child.message.context.recipient ≠ manager)
    (entered : enter child = .run running) (t : Frame.Run running (.exit (.ok raw)))
    (facts : FrameEntryFacts ⟨running, .ok raw, t⟩) (hashed : HashedAmong S₀ (did t))
    (settled : settle child raw = .ok (.success out gas meters w sub trail))
    (start : CountBooks (S₀ ++ listed) d child.checkpoint.world) :
    CountBooks (S₀ ++ listed) d w := by
  have kent : AccountKept manager child.checkpoint.world running.state.world :=
    (enter_keeps manager child prot callee).1 running entered
  have finished : Frame.rawFinished (.ok raw) = true := settle_success_rawFinished settled
  have kset : AccountKept manager raw.state.world w := (settle_world settled).2 manager callee
  obtain ⟨bytes, st, hraw⟩ := finished_form finished
  cases hraw
  obtain ⟨atExit, -⟩ := seededFrame_books apart ⟨running, _, t⟩ facts finished hashed
    (start.of_words (.of_kept kent)) bytes st rfl
  exact atExit.of_words (.of_kept kset)

/-- **A call that succeeded at entry keeps `CountBooks`**: it ran no code, and the manager's
words are as at its checkpoint. -/
theorem callDone_books_kept {S : List Bytes} {d : Int} {child : Frame} {out : Bytes} {gas : Nat}
    {meters : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (prot : child.checkpoint.world.state.Protected manager)
    (callee : child.message.kind = .call ∨ child.message.context.recipient ≠ manager)
    (entered : enter child = .done (.ok (.success out gas meters w sub trail)))
    (start : CountBooks S d child.checkpoint.world) : CountBooks S d w :=
  start.of_words
    (.of_kept ((enter_keeps manager child prot callee).2 out gas meters w sub trail entered))

/-- A ghost related to a world gives `CountBooks` there, for the offset the world has. -/
theorem CountBooks.of_books {S : List Bytes} {w : World} {G : Ghost} (books : RelOn S w G) :
    CountBooks S (((deltaCount w : Int) - (nonzeroDeltas S w : Int)) % 2 ^ 256) w :=
  ⟨rfl, G, books⟩

/-- Where the solvency invariant holds the offset is zero. -/
theorem CountBooks.of_lockFacts {S : List Bytes} {w : World} {G : Ghost}
    (facts : LockFactsOn S w) (books : RelOn S w G) : CountBooks S 0 w where
  count := by
    have h := facts.count
    omega
  books := ⟨G, books⟩

/-- **Two worlds with the same offset and the same deltas have the same count.** The numbers of
nonzero tracked deltas are equal, so the counts are equal modulo `2^256`, and each is a word. -/
theorem CountBooks.count_eq {S : List Bytes} {d : Int} {w w' : World} (h : CountBooks S d w)
    (h' : CountBooks S d w') (deltas : ∀ a c, delta w' a c = delta w a c) :
    deltaCount w' = deltaCount w := by
  have hc := h'.count
  rw [nonzeroDeltas_of_delta_eq deltas] at hc
  have h0 := h.count
  have l1 := tload_lt manager w' countSlot
  have l2 := tload_lt manager w countSlot
  unfold deltaCount at hc h0 ⊢
  omega

/-- **A call that ran code and returned every delta returned the count.** A child frame spawned
where the manager is protected and a ghost is related to the world, that ran code and settled in
success: if the frame entered as `FrameEntryFacts` says, the seeds hold what the manager hashed
inside it, and every delta in the world it returns is as at its checkpoint, then the count of open
deltas there is as at its checkpoint, and a ghost is related to that world. -/
theorem call_count_kept {S₀ listed : List Bytes} (apart : PreApart (S₀ ++ listed ++ constantPres))
    {child : Frame} {running : Frame.Running} {raw : Frame.Exit} {out : Bytes} {gas : Nat}
    {meters : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (prot : child.checkpoint.world.state.Protected manager)
    (callee : child.message.kind = .call ∨ child.message.context.recipient ≠ manager)
    (entered : enter child = .run running) (t : Frame.Run running (.exit (.ok raw)))
    (facts : FrameEntryFacts ⟨running, .ok raw, t⟩) (hashed : HashedAmong S₀ (did t))
    (settled : settle child raw = .ok (.success out gas meters w sub trail))
    {G : Ghost} (books : RelOn (S₀ ++ listed) child.checkpoint.world G)
    (deltas : ∀ a c, delta w a c = delta child.checkpoint.world a c) :
    deltaCount w = deltaCount child.checkpoint.world ∧ ∃ G', RelOn (S₀ ++ listed) w G' := by
  have start := CountBooks.of_books books
  have atEnd := call_books_kept apart prot callee entered t facts hashed settled start
  exact ⟨start.count_eq atEnd deltas, atEnd.books⟩

/-- **A call that succeeded at entry returned the count**, and a related ghost. -/
theorem callDone_count_kept {S : List Bytes} {child : Frame} {out : Bytes} {gas : Nat}
    {meters : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (prot : child.checkpoint.world.state.Protected manager)
    (callee : child.message.kind = .call ∨ child.message.context.recipient ≠ manager)
    (entered : enter child = .done (.ok (.success out gas meters w sub trail)))
    {G : Ghost} (books : RelOn S child.checkpoint.world G) :
    deltaCount w = deltaCount child.checkpoint.world ∧ ∃ G', RelOn S w G' := by
  have words : WordsEq child.checkpoint.world w :=
    .of_kept ((enter_keeps manager child prot callee).2 out gas meters w sub trail entered)
  exact ⟨deltaCount_words words, G, relOn_words words books⟩

end Blanc.V4.Headline

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PoolManager.GasModify
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)
open Blanc.Lift.UniswapV4.PositionManager.GasCallback (TakePairTransferWithPostedWorld)

/-! ## 6. A take's transfer -/

/-- **What the frames give of a take's transfer, for the count**: the transfer is a plain call or
its callee is not the manager; and when its code runs and the frame settles successfully, the
frame enters as `Headline.FrameEntryFacts` says and the seeds `S₀` hold what the manager hashed
inside it. A run that does not settle successfully is asked nothing: its work is undone. -/
def Lp.TransferTracked (S₀ : List Bytes) (nested : Frame) : Prop :=
  (nested.message.kind = .call ∨ nested.message.context.recipient ≠ manager) ∧
    ∀ (running : Frame.Running) (raw : Frame.Exit) (t : Frame.Run running (.exit (.ok raw))),
      enter nested = .run running →
      (∃ output gas meter w sub trail, settle nested raw = .ok (.success output gas meter w sub trail)) →
        Headline.FrameEntryFacts ⟨running, .ok raw, t⟩ ∧ Headline.HashedAmong S₀ (CallView.did t)

/-- **The world a take's transfer returns has the count of its checkpoint**, when every delta
there is as at the checkpoint. With the manager protected and a ghost related to the world at the
checkpoint, and the frames as `Lp.TransferTracked` says: the count of open deltas is the same at
the transfer's two ends, and a ghost is related to the world it returns. -/
theorem Lp.takeTransferReturn_count {S₀ listed : List Bytes}
    (apart : Proof.PreApart (S₀ ++ listed ++ constantPres)) {nested : Frame} {P : World → Prop}
    (result : PoolManager.GasUnlock.TakeTransferReturn nested P)
    (prot : nested.checkpoint.world.state.Protected manager)
    (tracked : Lp.TransferTracked S₀ nested)
    {G : Proof.Ghost} (books : Proof.RelOn (S₀ ++ listed) nested.checkpoint.world G)
    (deltas : ∀ a c, delta result.world a c = delta nested.checkpoint.world a c) :
    deltaCount result.world = deltaCount nested.checkpoint.world ∧
      ∃ G', Proof.RelOn (S₀ ++ listed) result.world G' := by
  rcases result.settled with done | ⟨running, raw, entered, ⟨t⟩, settled⟩
  · exact Headline.callDone_count_kept prot tracked.1 done books
  · obtain ⟨facts, hashed⟩ := tracked.2 running raw t entered ⟨_, _, _, _, _, _, settled⟩
    exact Headline.call_count_kept apart prot tracked.1 entered t facts hashed settled books deltas

/-- The count word a frame of the manager reads is the count of open deltas. -/
theorem tget_count_of_deltaCount {w w' : World} {C : CallContext}
    (hrec : C.recipient = managerWord.toAddress) (h : deltaCount w' = deltaCount w) :
    tget w' C PoolManager.countSlotU256 = tget w C PoolManager.countSlotU256 := by
  unfold tget
  rw [hrec, managerWord_toAddress, PoolManager.countSlotU256_eq]
  apply U256.toNat_inj
  exact h

/-- **A take's transfer that returns the deltas leaves the count, and a related ghost.** From a
witness of the transfer whose returned world has every delta as the posted world has it, with the
manager protected and a ghost related at the posted world, and the frames as
`Lp.TransferTracked` says: the transfer's returned world has the posted world's count word, a
related ghost, and the deltas. This is the take tail's count condition (`Lp.take1_post`), with the
deltas returned in place of `Lp.TransferAvoids`. -/
theorem Lp.take_count_post {S₀ listed : List Bytes}
    (apart : Proof.PreApart (S₀ ++ listed ++ constantPres)) {C : CallContext} {posted : World}
    {currency : U256} {take : Frame} {g d : Nat}
    (hrec : C.recipient = managerWord.toAddress)
    (prot : posted.state.Protected manager)
    {G : Proof.Ghost} (books : Proof.RelOn (S₀ ++ listed) posted G)
    (transfer : TakePairTransferWithPostedWorld take currency posted g d
      (fun world => ∀ a c, delta world a c = delta posted a c))
    (frames : Lp.TakeNested take currency posted (Lp.TransferTracked S₀)) :
    TakePairTransferWithPostedWorld take currency posted g d
      (fun world => tget world C PoolManager.countSlotU256 =
          tget posted C PoolManager.countSlotU256 ∧
        (∃ G', Proof.RelOn (S₀ ++ listed) world G') ∧
        ∀ a c, delta world a c = delta posted a c) :=
  Lp.takeTransfer_of_frames transfer frames fun nested result checkpoint tracked => by
    subst checkpoint
    obtain ⟨count, related⟩ :=
      Lp.takeTransferReturn_count apart result prot tracked books result.post
    exact ⟨tget_count_of_deltaCount hrec count, related, result.post⟩

end Blanc.V4

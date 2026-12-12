import Blanc.Chain.MemberPlaces
import Blanc.Lift.UniswapV4.PoolManager.SwapStoreOrigin
import Blanc.Uniswap.V4.Proof.F2Integrity
import Blanc.Uniswap.V4.Proof.NextWorldsHistory
import Blanc.Uniswap.V4.Proof.SolvencyCallCore
import Blanc.Uniswap.V4.Proof.SolvencyStepAssembly

/-! # A changed manager word between two observations

F2 classifies individual stores, including a store that writes back the
same word. A reader comparing two states needs the converse link from a
difference to a store. The interval is between places in the history.
The frame containing the store can have started before the first place.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

variable {hist : History} {p lo hi : hist.Place}

/-- The block-end reading supplies the root used by the place lemmas.
It also gives an observation at that very place. -/
theorem manager_rooted_at_reading {k : Nat} (fresh : Headline.FreshAtBlockEnd hist k) :
    ∃ (inHist : k < hist.runs.length) (j : hist.Place),
      hist.pt j = tipPoint (k + 1) hist.runs[k].post.state ∧ hist.Observed j ∧ ManagerRooted hist j := by
  obtain ⟨inHist, code, words⟩ := fresh
  obtain ⟨j, atTip⟩ := Blanc.Chain.History.tip_place hist (List.getElem?_eq_getElem inHist)
  refine ⟨inHist, j, atTip, .inl (by rw [atTip]; rfl), ?_⟩
  unfold ManagerRooted Rooted History.world
  rw [atTip]
  refine ⟨⟨code, ?_, fun key _ => Headline.tload_stateWorld_zero _ key⟩, tipPoint_quiet _ _ _⟩
  intro key width
  rcases words key.toU256 with owner | empty
  · exact Or.inl ((U256.toNat_toU256_of_lt width).symm.trans owner)
  · right
    change ((hist.runs[k].post.state.getStorage manager).get key.toU256).toNat = 0
    rw [empty]
    rfl

/-- A kept manager segment in the interval contains the store. The
segment's end node has not yet executed at the right boundary. -/
structure ManagerStoreBetween (hist : History) (p lo hi : hist.Place) (slot : Nat)
    (F w : Frame.Run.Node) : Prop where
  located : ∃ (a b entry : hist.Place) (v : Frame.Run.Visit) (prev : Option Frame.Run.Node)
      (n m : Frame.Run.Node), lo ≤ a ∧ a < b ∧ b ≤ hi ∧
      LocatedSegment hist p a b entry v prev n m ∧ F = v.node ∧ w ∈ segNodes n m ∧ w ≠ m
  frame : ManagerFrame F
  finished : Frame.rawFinished F.exit = true
  sized : FrameSized F
  member : w ∈ Frame.Run.spine F.run
  store : IsSStoreNode w
  key : (SStoreKey w).toNat = slot

private theorem store_on_change {slot : Nat} (width : slot < 2 ^ 256)
    (forks : UnderManagerForks hist) (rooted : ManagerRooted hist p)
    {a b : hist.Place} (afterRoot : p ≤ a) (bound : Boundary hist p a)
    (next : NextBoundary hist p a b) (left : lo ≤ a) (right : b ≤ hi)
    (changed : sload manager (hist.world b) slot ≠ sload manager (hist.world a) slot) :
    ∃ F w, ManagerStoreBetween hist p lo hi slot F w := by
  have coded := Owed.manager_stored_code_statement hist forks p a rooted afterRoot
  cases restored : (hist.pt b).restored with
  | true =>
    cases closes : (hist.pt b).closes
    · obtain ⟨_, _, hw⟩ := rollback_site rooted afterRoot bound next closes restored
      exact (changed (by rw [hw])).elim
    · obtain ⟨w, f, cr, raw, pc, st, visit, head, failed, kept, wa, wb, _, _⟩ :=
        undo_site rooted afterRoot bound next closes restored
      obtain ⟨ht, accounts⟩ :=
        undo_accounts_all hist a b w f cr raw pc st visit head failed kept wa wb
      exact (changed ((wordsEq_of_accounts ht (accounts manager).1).1 slot)).elim
  | false =>
    by_cases same : SameManagerFrame hist a b
    · have walk := solvency_owed_facts.1
      obtain ⟨entry, v, prev, n, m, segment⟩ := segLink_of_same_manager forks rooted afterRoot
        bound next restored same (Owed.manager_frames walk.1) walk.2.1 walk.2.2
      obtain ⟨frame, finished, _, sized⟩ := segment.frameFacts forks rooted walk.1
      have code : ((nodeWorldN n).state.get manager).code.size ≠ 0 :=
        segment.link.worldA ▸ coded.size_ne
      obtain ⟨_, _, _, indices⟩ := segment.spine
      by_contra missing
      apply changed
      rw [segment.link.worldA, segment.link.worldB]
      apply segment_sload_eq_of_sstore_ne segment.finish width code
      intro w seen before store eq
      have member := mem_spine_trans (List.mem_of_getElem? indices.first) (List.mem_of_mem_take seen)
      exact missing ⟨v.node, w, ⟨⟨a, b, entry, v, prev, n, m, left, next.1, right,
        segment, rfl, seen, before⟩, frame, finished, sized, member, store, eq⟩⟩
    · have adjacent := next_boundary_succ rooted next restored same
      rcases nextWorlds_history hist p a b
        ⟨forks, rooted, afterRoot, bound, adjacent, restored, same⟩ coded with
        ⟨words, _⟩ | ⟨_, _, words, _, _⟩
      · exact (changed (words.1 slot)).elim
      · exact (changed (words slot)).elim

/-- A persistent manager word that differs between observations was
written on a committed segment in that interval. -/
theorem manager_store_between {slot : Nat} (width : slot < 2 ^ 256)
    (forks : UnderManagerForks hist) (rooted : ManagerRooted hist p)
    (start : p ≤ lo) (ordered : lo ≤ hi) (first : hist.Observed lo) (last : hist.Observed hi)
    (changed : sload manager (hist.world hi) slot ≠ sload manager (hist.world lo) slot) :
    ∃ F w, ManagerStoreBetween hist p lo hi slot F w := by
  by_contra missing
  let I := fun j : hist.Place => lo ≤ j →
    sload manager (hist.world j) slot = sload manager (hist.world lo) slot
  have base : I p := by
    intro le
    rw [le_antisymm start le]
  apply changed
  refine boundary_induction (p := p) (q := hi) I base ?_ hi (le_trans start ordered)
    (le_refl hi) (.inr (.inr last)) ordered
  intro a b before atA step right ih left
  rcases eq_or_lt_of_le left with rfl | lt
  · rfl
  have prior : lo ≤ a := by
    by_contra earlier
    exact step.2.2 lo (not_le.mp earlier) lt (.inr (.inr first))
  apply Eq.trans _ (ih prior)
  by_contra different
  exact missing (store_on_change width forks rooted before atA step prior right different)

/-- A change to any of a position's three words identifies an owner's
liquidity call naming that exact position. -/
theorem position_store_between (forks : UnderManagerForks hist) (rooted : ManagerRooted hist p)
    (start : p ≤ lo) (ordered : lo ≤ hi) (first : hist.Observed lo) (last : hist.Observed hi)
    (x : Pos) (j : Nat) (offset : j < 3)
    (apart : ∀ F w, ManagerStoreBetween hist p lo hi (hashSlot (positionPre x) j) F w →
      PreApart (frameHashes F ++ namedPre F ++ x.readPre))
    (changed : sload manager (hist.world hi) (hashSlot (positionPre x) j) ≠
      sload manager (hist.world lo) (hashSlot (positionPre x) j)) :
    ∃ F w, ManagerStoreBetween hist p lo hi (hashSlot (positionPre x) j) F w ∧
      calldataSelector F.start.context.calldata = Blanc.V4.selModifyLiquidity ∧ liquidityPos F = x := by
  obtain ⟨F, w, h⟩ := manager_store_between (hashSlot_lt _ _) forks rooted start ordered first last changed
  exact ⟨F, w, h, positionStoresOwned F h.frame h.finished h.sized x j w h.member h.store
    offset h.key (apart F w h)⟩

/-- A change to a pool's base record, tick or bitmap identifies an entry
naming that pool. -/
theorem pool_store_between (forks : UnderManagerForks hist) (rooted : ManagerRooted hist p)
    (start : p ≤ lo) (ordered : lo ≤ hi) (first : hist.Observed lo) (last : hist.Observed hi)
    (key : PoolKey) (x : Bytes) (kind : PoolStatePre key x) (j : Nat) (offset : j < 8)
    (apart : ∀ F w, ManagerStoreBetween hist p lo hi (hashSlot x j) F w →
      PreApart (frameHashes F ++ namedPre F ++ [x, poolPre key, key.idPre]))
    (changed : sload manager (hist.world hi) (hashSlot x j) ≠
      sload manager (hist.world lo) (hashSlot x j)) :
    ∃ F w, ManagerStoreBetween hist p lo hi (hashSlot x j) F w ∧
      calldataSelector F.start.context.calldata ∈ poolSelectors ∧ (frameKey F).id = key.id := by
  obtain ⟨F, w, h⟩ := manager_store_between (hashSlot_lt _ _) forks rooted start ordered first last changed
  exact ⟨F, w, h, poolStoresNamed F h.frame h.finished h.sized key x j w h.member h.store
    kind offset h.key (apart F w h)⟩

end Blanc.V4.Proof

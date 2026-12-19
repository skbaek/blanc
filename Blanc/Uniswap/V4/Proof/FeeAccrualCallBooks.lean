import Blanc.Chain.SpineMembership
import Blanc.Chain.HashPremiseFacts
import Blanc.Uniswap.V4.Proof.SegmentStretch
import Blanc.Uniswap.V4.Proof.SolvencyNodes
import Blanc.Chain.HistoryFrameSizes
import Blanc.Chain.MessageTransient
import Blanc.Chain.WordsHistoryMessage
import Blanc.Lift.UniswapV4.PoolManager.UnlockFlag
import Blanc.Lift.UniswapV4.PoolManager.FeeSwapKeyFacts
import Blanc.Lift.UniswapV4.PoolManager.PoolStoreKeys
import Blanc.Uniswap.V4.Proof.DonateReadback
import Blanc.Uniswap.V4.Proof.FeeAccrualFacts
import Blanc.Uniswap.V4.Proof.BeforeSelFacts
import Blanc.Uniswap.V4.Proof.SwapEndpoint
import Blanc.Uniswap.V4.Proof.GrowthFrame
import Blanc.Uniswap.V4.Proof.GrowthFrameSwap
import Blanc.Uniswap.V4.Proof.GrowthFrameModify
import Blanc.Uniswap.V4.Proof.OwedCodeRoot
import Blanc.Chain.CodeHistoryTop
import Blanc.Uniswap.V4.Proof.OwedStatic
import Blanc.Uniswap.V4.Proof.SegmentDispatch
import Blanc.Chain.DoneCallFacts
import Blanc.Chain.RecipientsFacts
import Blanc.Chain.Rollback
import Blanc.Chain.SiteFacts
import Blanc.Lift.UniswapV4.PoolManager.WalkCore
import Blanc.Chain.ScanFramesFacts
import Blanc.Chain.CodeHistoryBody
import Blanc.Lift.WordBits
import Blanc.Chain.WordsHistorySettlement
import Blanc.CL.SwapInside
import Jaune.WordFacts
import Blanc.Uniswap.V4.Headline.FeeAccrual
import Blanc.Uniswap.V4.Proof.Solvency
import Blanc.Uniswap.V4.Proof.SolvencyBook
import Blanc.Uniswap.V4.Proof.ModifyLiquidityRefines
import Blanc.CL.Model.ModifyLiquidityLaw
import Blanc.Uniswap.V4.Proof.SolvencySegmentCore

/-! Initial pool books, their recorded positions and fixed retained hash inputs. -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Proof

/-- The spacing of call-view hash bases keeps every tracked record slot separate, including
the offset one below a base. It also keeps those slots clear of the manager's plain slots. -/
theorem NoSlotCollision.preApart {hist : History} {listed : Finset Bytes} {P : List Bytes}
    (h : NoSlotCollision hist listed)
    (included : ∀ p ∈ P, p ∈ managerHashed hist ++ listed.toList ++ constantPres) : PreApart P :=
  hashSlotsApart_of_spacing h.1 h.2 included

/-- The hash premise over a list of listed preimages, as the seeded walks take it: what the
manager hashed in the history, the list and the manager's constants are apart. -/
theorem NoSlotCollision.preApart_listed {hist : History} {listed : List Bytes}
    (separated : NoSlotCollision hist listed.toFinset) :
    PreApart ((managerHashed hist ++ listed) ++ constantPres) := by
  apply separated.preApart
  intro pre member
  simpa only [List.mem_append, Finset.mem_toList, List.mem_toFinset] using member

/-- At a fresh block end all separated pool records have zero storage, so they are
related to the empty pool model. -/
theorem relOn_freshManager {s : State} {S : List Bytes} (fresh : FreshManager s)
    (apart : PreApart S) : RelOn S (stateWorld s) emptyGhost := by
  intro key _
  have zero {pre : Bytes} (member : pre ∈ S) (j : Nat) (small : j < 8) :
      sload manager (stateWorld s) (hashSlot pre j) = 0 := by
    have clear := apart.2 pre member j (mem_slotOffsets small) ownerSlot (by decide)
    rcases fresh.2 (hashSlot pre j).toU256 with atOwner | empty
    · rw [U256.toNat_toU256_of_lt (hashSlot_lt pre j)] at atOwner
      exact (clear atOwner).elim
    · change ((s.getStorage manager).get (hashSlot pre j).toU256).toNat = 0
      rw [empty, U256.toNat_zero]
  exact .inr ⟨poolUninit_of_zero (fun h => zero h) (fun _ h => zero h)
    (fun _ h => zero h 0 (by decide)) (fun _ h => zero h), emptyGhost_potential key⟩

end Blanc.V4.Headline

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- Positive stored liquidity identifies a live model position. Its model range is ordered and
both of its endpoint ticks have positive gross liquidity in the same world. -/
theorem position_ticks_of_relOn {S : List Bytes} {w : World} {G : Ghost} {x : Pos}
    (related : RelOn S w G) (listed : ∀ pre ∈ x.readPre, pre ∈ S)
    (positive : 0 < positionLiquidity w x) :
    x.lo < x.hi ∧
      0 < (tickInfo w x.key x.lo).liquidityGross ∧
      0 < (tickInfo w x.key x.hi).liquidityGross := by
  have idListed := listed x.key.idPre (by simp only [Pos.readPre, List.mem_cons, true_or])
  have baseListed := listed (poolPre x.key) (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have loListed := listed (tickPre x.key x.lo) (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have hiListed := listed (tickPre x.key x.hi) (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have keyListed := listed x.keyPre (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have posListed := listed (positionPre x) (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  let k := kOf x
  have named : posOf x.key k = x := posOf_kOf x
  have storeLiquidity :
      ((poolStoreOn S w x.key).positions k).liquidity = positionLiquidity w x := by
    unfold poolStoreOn
    dsimp only
    rw [named, ite_eq_left (show positionPre x ∈ S ∧ x.keyPre ∈ S from ⟨posListed, keyListed⟩)]
  rcases related x.key (mem_poolKeysOf_iff.mpr ⟨idListed, baseListed⟩) with
    ⟨inv, refines, _⟩ | ⟨uninit, _⟩
  · have live : k ∈ (G x.key).live := by
      apply (inv.1.live k).mpr
      rw [← refines.posLiquidity k, storeLiquidity]
      exact positive
    have ordered : x.lo < x.hi := (inv.1.range k live).1
    have loGross := (refines.tickOn x.lo.property loListed).gross
    have hiGross := (refines.tickOn x.hi.property hiListed).gross
    have hlo := Blanc.CL.Model.gross_ge_one inv.1 live
      (t := x.lo.val) (Or.inl (show Blanc.CL.Model.PositionKey.lower k = x.lo.val from rfl))
    have hhi := Blanc.CL.Model.gross_ge_one inv.1 live
      (t := x.hi.val) (Or.inr (show Blanc.CL.Model.PositionKey.upper k = x.hi.val from rfl))
    rw [← refines.posLiquidity k, storeLiquidity] at hlo hhi
    refine ⟨ordered, ?_, ?_⟩
    · rw [loGross]
      omega
    · rw [hiGross]
      omega
  · have zero := congrArg Blanc.CL.Model.PositionStore.liquidity (uninit.positions k)
    rw [storeLiquidity] at zero
    exact (Nat.ne_of_gt positive zero).elim

end Blanc.V4.Proof

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- A segment whose hashes are already listed introduces no new parsed records. -/
theorem trackedSegmentInputs {S localInputs : List Bytes} (w : World)
    (apart : PreApart (S ++ constantPres)) (tracked : ∀ x ∈ localInputs, x ∈ S) :
    PreApart (S ++ localInputs ++ constantPres) ∧ FreshZero S localInputs w ∧
      ParseZero S (S ++ localInputs) w := by
  have same (x : Bytes) : x ∈ S ++ localInputs ↔ x ∈ S := by
    rw [List.mem_append]
    exact ⟨fun hx => hx.elim id (tracked x), Or.inl⟩
  have separation : PreApart (S ++ localInputs ++ constantPres) :=
    preApart_sub apart fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ ((same x).mp hx)
      · exact List.mem_append_right _ hx
  have zero : FreshZero S localInputs w :=
    fun x hx new => (new (tracked x hx)).elim
  have parsed : ParseZero S (S ++ localInputs) w := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha new
      exact (new (mem_claimHoldersOf_iff.mpr ((same _).mp (mem_claimHoldersOf_iff.mp ha)))).elim
    · intro key hk new
      exact (new ((mem_poolKeysOf_congr same key).mp hk)).elim
    · intro key _ k _ new member
      exact (new ((same _).mp member)).elim
  exact ⟨separation, zero, parsed⟩

/-- A segment that hashes only tracked preimages preserves the relation over the same seed list.
There are no newly exposed records, so the segment's new-record premises hold by membership. -/
theorem SegmentRulesAt.fixedSeeds {F n m : Frame.Run.Node} (rules : SegmentRulesAt F)
    {S : List Bytes} {prev : Option Frame.Run.Node} {G : Ghost}
    (managerFrame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (staticKept : AllStaticProtectedKept F) (sized : FrameSized F)
    (start : SegStartDone F prev n) (finish : SegEndN n m)
    (priorHashes : PriorFrameHashes F n S) (priorUnlock : PriorCallsKeepUnlocked F prev n)
    (priorPrice : PriorKeepsPrice F n S) (priorRelated : PriorStartsRelated F n)
    (recipient : RecipientOK F.start) (coded : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (apart : PreApart (S ++ constantPres))
    (tracked : ∀ x ∈ segPreN n m, x ∈ S)
    (related : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn S (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' := by
  obtain ⟨separation, zero, parsed⟩ := trackedSegmentInputs (nodeWorldN n) apart tracked
  have same (x : Bytes) : x ∈ S ++ segPreN n m ↔ x ∈ S := by
    rw [List.mem_append]
    exact ⟨fun hx => hx.elim id (tracked x), Or.inl⟩
  obtain ⟨G', related', effect⟩ := rules S prev n m G managerFrame finished staticKept sized
    start finish priorHashes priorUnlock priorPrice priorRelated recipient coded separation zero parsed related
  exact ⟨G', relOn_congr same related', effect⟩

end Blanc.V4.Proof

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof

/-- A manager instruction represented in a block's view contributes its hash to the
history's retained hash inputs. -/
theorem mem_managerHashed_of_step {hist : History} {r : Block.Run hist.cfg}
    (inHistory : r ∈ hist.runs) {before : Frame.Running}
    (observed : Item.step before ∈ everywhere (blockDid r))
    (running : RunsAs manager before.context = true) {pre : Bytes}
    (hashed : hashInput? before = some pre) :
    pre ∈ managerHashed hist := by
  unfold managerHashed
  apply List.mem_flatMap_of_mem inHistory
  refine List.mem_filterMap.mpr ⟨.step before, observed, ?_⟩
  rw [managerHash?, ite_eq_left running]
  exact hashed

/-- The hashes of a retained manager spine belong to the fixed history list. -/
theorem spine_hashes_mem_managerHashed {hist : History} {r : Block.Run hist.cfg}
    (inHistory : r ∈ hist.runs) {F : Frame.Run.Node}
    (retained : ∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid r))
    (managerFrame : RunsAs manager F.start.context = true) :
    ∀ node ∈ Frame.Run.spine F.run, ∀ pre,
      hashedAt? (bare node) = some pre → pre ∈ managerHashed hist := by
  intro node inSpine pre hashed
  have inView := mem_everywhere (spine_step_mem_did F.run node inSpine)
  have running : RunsAs manager node.start.context = true := by
    rw [spine_context F.run node inSpine]
    exact managerFrame
  exact mem_managerHashed_of_step inHistory (retained _ inView) running hashed

/-- Hashes in a prefix of the retained spine are all present in the history list. -/
theorem priorFrameHashes_of_retained {hist : History} {r : Block.Run hist.cfg} {F n : Frame.Run.Node}
    (inHistory : r ∈ hist.runs)
    (retained : ∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid r))
    (managerFrame : RunsAs manager F.start.context = true) (listed : List Bytes) :
    PriorFrameHashes F n (managerHashed hist ++ listed) := by
  intro earlierNodes prefixSpine pre member
  obtain ⟨node, found, hashed⟩ := List.mem_filterMap.mp member
  have inSpine : node ∈ Frame.Run.spine F.run :=
    prefixSpine.symm ▸ List.mem_append_left _ found
  exact List.mem_append_left _ (spine_hashes_mem_managerHashed inHistory retained managerFrame
    node inSpine pre hashed)

/-- The hashes of a segment of a retained frame are in the history list. -/
theorem segPreN_mem_managerHashed {hist : History} {r : Block.Run hist.cfg}
    (inHistory : r ∈ hist.runs) {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (retained : ∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid r))
    (managerFrame : RunsAs manager F.start.context = true) (listed : List Bytes)
    (start : SegStartDone F prev n) :
    ∀ pre ∈ segPreN n m, pre ∈ managerHashed hist ++ listed := by
  intro pre member
  obtain ⟨node, inSegment, hashed⟩ := List.mem_filterMap.mp member
  have inSpine : node ∈ Frame.Run.spine n.run := List.mem_of_mem_take inSegment
  obtain ⟨earlierNodes, suffix⟩ := Blanc.Lift.Keys.spine_split_of_mem (start.mem)
  have inFrame : node ∈ Frame.Run.spine F.run := suffix.symm ▸ List.mem_append_right _ inSpine
  exact List.mem_append_left _
    (spine_hashes_mem_managerHashed inHistory retained managerFrame node inFrame pre hashed)

/-- The native retained-call hash premise gives all the slot and hash inputs to the
deployed segment's pool-books rule. The remaining local rules describe the entered frame
and the earlier segment boundaries in that same frame. -/
theorem retainedSegment_poolBooks {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {listed : List Bytes} {G : Ghost}
    (retained : ∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block))
    (separated : NoSlotCollision hist listed.toFinset)
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (staticKept : AllStaticProtectedKept F) (sized : FrameSized F)
    (start : SegStartDone F prev n) (finish : SegEndN n m)
    (priorUnlock : PriorCallsKeepUnlocked F prev n)
    (priorPrice : PriorKeepsPrice F n (managerHashed hist ++ listed))
    (priorRelated : PriorStartsRelated F n) (recipient : RecipientOK F.start)
    (coded : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (books : RelOn (managerHashed hist ++ listed) (nodeWorldN n) G) :
    ∃ G', RelOn (managerHashed hist ++ listed) (nodeWorldN m) G' ∧
      SegmentEffectStatic F (managerHashed hist ++ listed) prev n m G G' := by
  exact (segmentRulesDone F).fixedSeeds frame finished staticKept sized start finish
    (priorFrameHashes_of_retained inHistory retained frame.runsAs listed)
    priorUnlock priorPrice priorRelated recipient coded separated.preApart_listed
    (segPreN_mem_managerHashed inHistory retained frame.runsAs listed start) books

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.V4

/-- Summing the word credits agrees with reducing the natural sum to a word once. -/
theorem totalGrowth_eq_sum (credits : List Blanc.CL.StepCredit) :
    totalGrowth credits = ((credits.map (fun c : Blanc.CL.StepCredit => c.growth.toNat)).sum).toU256 := by
  induction credits with
  | nil => rfl
  | cons credit rest ih =>
    change credit.growth + totalGrowth rest =
      (credit.growth.toNat + (rest.map (fun c : Blanc.CL.StepCredit => c.growth.toNat)).sum).toU256
    rw [ih, ← Nat.toU256_add_toU256, toU256_toNat]

/-- Combining consecutive sets of credits adds their growth modulo the word size. -/
theorem totalGrowth_append (left right : List Blanc.CL.StepCredit) :
    totalGrowth (left ++ right) = totalGrowth left + totalGrowth right := by
  simp only [totalGrowth_eq_sum, List.map_append, List.sum_append, Nat.toU256_add_toU256]

/-- The statement's range filter counts the same credits as the local swap law. -/
theorem totalGrowth_inRange (r : TickRange) (credits : List Blanc.CL.StepCredit) :
    totalGrowth (credits.filter fun c => decide (r.Contains c.tick)) =
      (Blanc.CL.creditsIn r.lo r.hi credits).toU256 := by
  rw [totalGrowth_eq_sum]
  rfl

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Proof

/-- The pool books start at the selected block end over the retained manager hashes and
the statement's listed preimages. -/
theorem poolBooks_atFreshEnd {hist : History} {k : Nat} {listed : List Bytes}
    (fresh : FreshAtBlockEnd hist k) (separated : NoSlotCollision hist listed.toFinset) :
    ∃ kIn : k < hist.runs.length,
      hist.runs[k].post.state.getCode manager = managerCode ∧
      RelOn (managerHashed hist ++ listed) (stateWorld hist.runs[k].post.state) emptyGhost := by
  obtain ⟨kIn, h⟩ := fresh
  refine ⟨kIn, h.1, relOn_freshManager h (separated.preApart ?_)⟩
  intro pre member
  rcases List.mem_append.mp member with hashed | read
  · exact List.mem_append_left _ (List.mem_append_left _ hashed)
  · exact List.mem_append_left _
      (List.mem_append_right _ (Finset.mem_toList.mpr (List.mem_toFinset.mpr read)))

/-- Moving between two states that agree on the manager's persistent storage keeps the
same pool books. -/
theorem relOn_of_storageUnchanged {w w' : World} {S : List Bytes} {G : Ghost}
    (kept : StorageUnchanged manager w.state w'.state) (related : RelOn S w G) :
    RelOn S w' G := by
  apply relOn_sload _ related
  intro slot
  unfold sload
  rw [kept]

/-- The fee statement's ordering fact follows from the pool books at observed block ends. -/
theorem liquidityOnlyInOrder_of_poolBooks
    (carried : ∀ (hist : History), UnderManagerForks hist →
      ∀ (listed : List Bytes) (k m : Nat) (mIn : m < hist.runs.length),
        FreshAtBlockEnd hist k → k ≤ m → NoSlotCollision hist listed.toFinset →
        ∃ G, RelOn (managerHashed hist ++ listed) (stateWorld hist.runs[m].post.state) G) :
    LiquidityOnlyInOrder := by
  intro hist forks x k m mIn fresh later separated positive
  obtain ⟨G, books⟩ := carried hist forks x.readPre k m mIn fresh later (managerHashesApart_iff.mp separated)
  exact (position_ticks_of_relOn books (fun _ member => List.mem_append_right _ member) positive).1

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof

/-- Balance credits in a block's withdrawals and rewards keep the runtime code and pool books. -/
theorem poolBooks_addBalance {s : State} {S : List Bytes} {G : Ghost}
    (code : s.getCode manager = managerCode) (books : RelOn S (stateWorld s) G)
    (recipient : Address) (amount : U256) :
    (s.addBalance recipient amount).getCode manager = managerCode ∧
      RelOn S (stateWorld (s.addBalance recipient amount)) G := by
  have managerProtected : s.Protected manager := Or.inr (by
    change (s.getCode manager).size ≠ 0
    rw [code]
    exact managerCode_size_ne)
  exact ⟨code_addBalance managerCode_size_ne code recipient amount,
    relOn_of_storageUnchanged (addBalance_storageUnchanged manager managerProtected recipient amount) books⟩

/-- Collecting two lists of successful credit outcomes concatenates their credit lists. -/
theorem collect_append {left right : List (Blanc.CL.Outcome (List Blanc.CL.StepCredit))}
    {lc rc : List Blanc.CL.StepCredit} (lOk : collect left = .ok lc) (rOk : collect right = .ok rc) :
    collect (left ++ right) = .ok (lc ++ rc) := by
  induction left generalizing lc with
  | nil =>
    change Blanc.CL.Outcome.ok [] = .ok lc at lOk
    cases lOk
    simpa only [List.nil_append] using rOk
  | cons head tail ih =>
    cases head with
    | revert => cases lOk
    | outOfFuel => cases lOk
    | ok gained =>
      cases tailOk : collect tail with
      | revert =>
        rw [collect, tailOk] at lOk
        cases lOk
      | outOfFuel =>
        rw [collect, tailOk] at lOk
        cases lOk
      | ok rest =>
        rw [collect, tailOk] at lOk
        change Blanc.CL.Outcome.ok (gained ++ rest) = .ok lc at lOk
        cases lOk
        rw [List.cons_append, collect, ih tailOk]
        change Blanc.CL.Outcome.ok (gained ++ (rest ++ rc)) = .ok ((gained ++ rest) ++ rc)
        rw [List.append_assoc]

/-- Sum the fee changes of the actual recorded block views. The block rule supplies the local
settlement and bytecode facts, including how a nested callback's credits enter its block total. -/
theorem feeAccrual_of_blocks {hist : History} {key : PoolKey} {side : Side} {r : TickRange}
    {m n : Nat}
    (blockRule : ∀ j (inHistory : j < hist.runs.length), m < j → j ≤ n →
      ∃ cs, collect ((everywhere (blockDid hist.runs[j])).map (itemCredits key side)) = .ok cs ∧
        feeGrowthInside (stateWorld hist.runs[j].post.state) key side r =
          feeGrowthInside (stateWorld hist.runs[j].parent.state) key side r +
            totalGrowth (cs.filter fun c => decide (r.Contains c.tick))) :
    ∀ (inHistory : n < hist.runs.length) (ordered : m ≤ n),
      ∃ cs, creditsAfter hist key side m n = .ok cs ∧
        feeGrowthInside (stateWorld hist.runs[n].post.state) key side r =
          feeGrowthInside (stateWorld (hist.runs[m]'(by omega)).post.state) key side r +
            totalGrowth (cs.filter fun c => decide (r.Contains c.tick)) := by

  have accumulate : ∀ last (inHistory : last < hist.runs.length) (ordered : m ≤ last), last ≤ n →
      ∃ cs, creditsAfter hist key side m last = .ok cs ∧
        feeGrowthInside (stateWorld hist.runs[last].post.state) key side r =
          feeGrowthInside (stateWorld (hist.runs[m]'(by omega)).post.state) key side r +
            totalGrowth (cs.filter fun c => decide (r.Contains c.tick)) := by
    intro last inHistory ordered within
    induction last, ordered using Nat.le_induction with
    | base =>
      refine ⟨[], ?_, ?_⟩
      · rw [creditsAfter, didAfter_self]
        rfl
      · rw [List.filter_nil]
        change _ = _ + (0 : U256)
        exact (U256.add_zero _).symm
    | succ n ordered ih =>
      obtain ⟨prior, priorOk, priorGrowth⟩ := ih (by omega) (by omega)
      obtain ⟨added, addedOk, addedGrowth⟩ := blockRule (n + 1) inHistory (by omega) within
      refine ⟨prior ++ added, ?_, ?_⟩
      · unfold creditsAfter at priorOk ⊢
        rw [didAfter_succ hist ordered inHistory, List.map_append]
        exact collect_append priorOk addedOk
      · rw [List.filter_append, totalGrowth_append, addedGrowth,
          ← consecutive_block_boundary hist.isHistory n inHistory, priorGrowth,
          Blanc.Lift.WordBits.U256.add_assoc]
  exact fun hn ordered => accumulate n hn ordered (Nat.le_refl _)

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof

private def firstSpineReply (F : Frame.Run.Node) :
    Option (Message × Except Fault Frame.Result × World) :=
  (firstCallNode F).bind fun n =>
    (nodeSpawn n).bind fun sp =>
      n.parentNext.map fun next => (sp.child.message, sp.result, next.start.state.world)

/-- The first call in a finished frame's view reads the reply and resumption recorded by the
same frame's bytecode walk. The comparison never walks a child frame. -/
private theorem firstCall_did_eq_spine (F : Frame.Run.Node) (finished : Frame.rawFinished F.exit = true) :
    (firstCall (did F.run)).map (fun (call, after) => (call.message, call.result, after)) =
      firstSpineReply F := by
  rcases F with ⟨r, out, run⟩
  suffices aux : ∀ {r e} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
      (exited : e = .exit out), Frame.rawFinished out = true →
      (firstCall (did t)).map (fun (call, after) => (call.message, call.result, after)) =
        firstSpineReply ⟨r, out, exited ▸ t⟩ from aux run out rfl finished
  intro r e t
  induction t with
  | stop =>
    intro out exited
    cases exited
  | halt stepped =>
    intro out exited _
    cases exited
    rw [did]
    simp only [firstCall, firstSpineReply, firstCallNode, Frame.Run.spine, List.find?_cons,
      IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_none,
      List.find?_nil, Option.map_none]
    rfl
  | next stepped rest ih =>
    intro out exited finished
    cases exited
    rw [did, firstCall]
    rw [ih out rfl finished]
    unfold firstSpineReply firstCallNode
    rw [Frame.Run.spine, List.find?_cons]
    rfl
  | callDone stepped entered returned rest ih =>
    intro out exited _
    cases exited
    rw [did]
    simp only [firstCall, firstSpineReply, firstCallNode, Frame.Run.spine, List.find?_cons,
      IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_some,
      Option.map_some, nodeSpawn, spawnOf, bare, Frame.Run.Node.parentNext]
    rfl
  | callRan stepped entered child returned rest ihChild ihRest =>
    intro out exited _
    cases exited
    rw [did]
    simp only [firstCall, firstSpineReply, firstCallNode, Frame.Run.spine, List.find?_cons,
      IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_some,
      Option.map_some, nodeSpawn, spawnOf, bare, Frame.Run.Node.parentNext]
    rfl
  | callDoneEnd stepped entered returned =>
    intro out exited finished
    cases exited
    rw [resumeCaller_error_raw returned] at finished
    cases finished
  | callRanEnd stepped entered child returned ihChild =>
    intro out exited finished
    cases exited
    rw [resumeCaller_error_raw returned] at finished
    cases finished

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PoolManager

private theorem beforeCall_spawn {F n : Frame.Run.Node} {sel : Nat}
    (before : beforeCall F sel = some n) : ∃ sp, nodeSpawn n = some sp := by
  unfold beforeCall at before
  split at before
  · rename_i first found
    split at before
    · rename_i sp spawned
      split at before
      · cases before
        exact ⟨sp, spawned⟩
      · cases before
    · cases before
  · cases before

private theorem beforeCallback_reply {F u : Frame.Run.Node} {sel : Nat}
    (finished : Frame.rawFinished F.exit = true) (update : updateNode F sel = some u) :
    (beforeCallback (did F.run) sel).map (fun (made, after) => (made.result, after)) =
      (beforeSpawn F sel).map (fun sp => (sp.result, nodeWorldN u)) := by
  let selected (entry : Message × Except Fault Frame.Result × World) :
      Option (Except Fault Frame.Result × World) :=
    if calldataSelector entry.1.context.calldata = sel then some entry.2 else none
  have view :
      (beforeCallback (did F.run) sel).map (fun (made, after) => (made.result, after)) =
        (firstSpineReply F).bind selected := by
    rw [← firstCall_did_eq_spine F finished]
    unfold beforeCallback
    cases firstCall (did F.run) with
    | none => rfl
    | some hit =>
      simp only [Option.filter, Option.map_some, Option.bind_some, selected, decide_eq_true_eq]
      split <;> rfl
  rw [view]
  unfold firstSpineReply beforeSpawn
  unfold updateNode at update
  cases head : firstCallNode F with
  | none =>
    simp only [head, Option.bind_none, beforeCall, Option.map_none]
  | some node =>
    cases spawned : nodeSpawn node with
    | none =>
      simp only [head, spawned, Option.bind_some, Option.bind_none, beforeCall, Option.map_none]
    | some sp =>
      by_cases select : calldataSelector sp.child.message.context.calldata = sel
      · have identified : beforeCall F sel = some node := by
          simp only [beforeCall, head, spawned, ite_eq_left select]
        rw [identified] at update
        change node.parentNext = some u at update
        simp only [spawned, identified, update, Option.bind_some, Option.map_some]
        change selected (sp.child.message, sp.result, u.start.state.world) =
          some (sp.result, nodeWorldN u)
        simp only [selected, select, ↓reduceIte, nodeWorldN]
      · have skipped : beforeCall F sel = none := by
          simp only [beforeCall, head, spawned, ite_eq_right select]
        simp only [spawned, skipped, Option.bind_some, Option.bind_none, Option.map_none]
        cases continued : node.parentNext with
        | none => rfl
        | some after =>
          change selected (sp.child.message, sp.result, after.start.state.world) = none
          simp only [selected, select, ↓reduceIte]

/-- The reviewed call decoder and the bytecode update use the same callback result and pool
world. With no selected callback, the manager's first instruction keeps the entry world. -/
theorem callInputs_atUpdate {F u : Frame.Run.Node} {sel : Nat} {made : Call}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (atEntry : made.start = F.start.state.world) (update : updateNode F sel = some u) :
    (beforeCallback (did F.run) sel).map (·.1.result) = (beforeSpawn F sel).map (·.result) ∧
      poolReadIn made (did F.run) sel = nodeWorldN u := by
  have reply := beforeCallback_reply finished update
  cases callback : beforeCall F sel with
  | none =>
    have input : F.parentNext = some u := by
      simpa only [updateNode, callback] using update
    cases viewed : beforeCallback (did F.run) sel with
    | none =>
      simp only [viewed, beforeSpawn, callback, Option.bind_none, Option.map_none, poolReadIn,
        atEntry, nodeWorldN, managerFrame_entry_world frame input, and_self]
    | some result =>
      simp only [viewed, beforeSpawn, callback, Option.bind_none, Option.map_some,
        Option.map_none, reduceCtorEq] at reply
  | some node =>
    obtain ⟨sp, spawned⟩ := beforeCall_spawn callback
    cases viewed : beforeCallback (did F.run) sel with
    | none =>
      simp only [viewed, beforeSpawn, callback, spawned, Option.bind_some,
        Option.map_some, Option.map_none, reduceCtorEq] at reply
    | some result =>
      rcases result with ⟨call, after⟩
      simp only [viewed, beforeSpawn, callback, spawned, Option.bind_some, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at reply
      simp only [viewed, beforeSpawn, callback, spawned, Option.bind_some, Option.map_some,
        poolReadIn, reply.1, reply.2, and_self]

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof

/-- The call observation for a finished frame running the manager's deployed code. -/
structure ManagerCallOnView (made : Call) (F : Frame.Run.Node) : Prop where
  frame : ManagerFrame F
  finished : Frame.rawFinished F.exit = true
  ranCode : made.ranCode = true
  success : succeeded made.result = true
  calldata : made.message.context.calldata = F.start.context.calldata
  recipient : made.message.context.recipient = F.start.context.recipient
  start : made.start = F.start.state.world

private theorem ManagerCallOnView.runsAs {made : Call} {F : Frame.Run.Node}
    (view : ManagerCallOnView made F) : RunsAs manager made.message.context = true := by
  unfold RunsAs
  rw [view.recipient]
  exact view.frame.runsAs

private theorem growthInside_add_of_mod {key : PoolKey} {side : Side} {r : TickRange}
    {before after : World} {growth : Nat}
    (changes : feeGrowthInsideAt after key side.idx r.lo r.hi =
      (feeGrowthInsideAt before key side.idx r.lo r.hi + growth) % 2 ^ 256) :
    feeGrowthInside after key side r = feeGrowthInside before key side r + growth.toU256 := by
  unfold feeGrowthInside
  rw [changes, Nat.toU256_add_toU256]
  apply U256.toNat_inj
  simp only [U256.toNat_toU256, Nat.lowBits, Nat.mod_mod]

private theorem readsPoolIn_of_beforeSel {made : Call} {inside : List Item} {sel : Nat}
    (h : beforeSelOf made = some sel) : readsPoolIn made inside = poolReadIn made inside sel := by
  unfold readsPoolIn
  rw [h]

/-- A successful swap item's computed credits account for the corresponding local pool update.
Callbacks contribute through their own items. -/
theorem swapItem_atUpdate {F n m u : Frame.Run.Node} {made : Call} {resumed : World}
    {key : PoolKey} {side : Side} {r : TickRange}
    (view : ManagerCallOnView made F) (selector : calldataSelector F.start.context.calldata = selSwap)
    (pool : (frameKey F).id = key.id) (update : updateNode F selBeforeSwap = some u)
    {q : Blanc.CL.SwapParams} {result : Blanc.CL.SwapResult}
    (decoded : swapParams F.start.context.calldata key ((beforeSpawn F selBeforeSwap).map (·.result)) = some q)
    (swapped : Blanc.CL.swap (poolView (nodeWorldN u) key) q = .ok result)
    (growth : feeGrowthInsideAt (nodeWorldN m) key side.idx r.lo r.hi =
      (feeGrowthInsideAt (nodeWorldN n) key side.idx r.lo r.hi +
        if side.idx = paidOf F.start.context.calldata then Blanc.CL.creditsIn r.lo r.hi result.credits else 0) %
        2 ^ 256) :
    ∃ credits, itemCredits key side (.call made (did F.run) resumed) = .ok credits ∧
      feeGrowthInside (nodeWorldN m) key side r = feeGrowthInside (nodeWorldN n) key side r +
        totalGrowth (credits.filter fun c => decide (r.Contains c.tick)) := by
  obtain ⟨reply, world⟩ := callInputs_atUpdate view.frame view.finished view.start update
  have active : RunsAs manager made.message.context = true ∧ made.ranCode = true ∧
      succeeded made.result = true ∧ (calldataKey made.message.context.calldata 0).id = key.id :=
    ⟨view.runsAs, view.ranCode, view.success, by rw [view.calldata]; exact pool⟩
  have reads : readsPoolIn made (did F.run) = nodeWorldN u := by
    rw [readsPoolIn_of_beforeSel (beforeSelOf_eq_swap (by rw [view.calldata]; exact selector))]
    exact world
  have evaluated : itemCredits key side (.call made (did F.run) resumed) =
      if paidOf F.start.context.calldata ≠ side.idx then .ok [] else
        Blanc.CL.swapCredits (poolView (nodeWorldN u) key) q := by
    unfold itemCredits callCredits
    dsimp only
    rw [ite_eq_left active, reads, view.calldata, ite_eq_left selector, reply, decoded]
    rfl
  by_cases paid : side.idx = paidOf F.start.context.calldata
  · refine ⟨result.credits, ?_, ?_⟩
    · rw [evaluated, ite_eq_right (fun other => other paid.symm), Blanc.CL.swapCredits, swapped]
      rfl
    · rw [ite_eq_left paid] at growth
      rw [totalGrowth_inRange]
      exact growthInside_add_of_mod growth
  · refine ⟨[], ?_, ?_⟩
    · rw [evaluated, ite_eq_left (fun equal => paid equal.symm)]
    · rw [ite_eq_right paid] at growth
      change _ = _ + (0 : U256)
      exact growthInside_add_of_mod growth

/-- A successful donation item's single credit accounts for the corresponding pool update. -/
theorem donateItem_atUpdate {F n m u : Frame.Run.Node} {made : Call} {resumed : World}
    {key : PoolKey} {side : Side} {r : TickRange} {credit : Blanc.CL.StepCredit}
    (view : ManagerCallOnView made F) (selector : calldataSelector F.start.context.calldata = selDonate)
    (pool : (frameKey F).id = key.id) (update : updateNode F selBeforeDonate = some u)
    (donated : Blanc.CL.donateCredit (poolView (nodeWorldN u) key) (calldataWord F.start.context.calldata 5)
      (calldataWord F.start.context.calldata 6) side.idx = some credit)
    (growth : feeGrowthInsideAt (nodeWorldN m) key side.idx r.lo r.hi =
      (feeGrowthInsideAt (nodeWorldN n) key side.idx r.lo r.hi +
        if r.Contains credit.tick then credit.growth.toNat else 0) % 2 ^ 256) :
    itemCredits key side (.call made (did F.run) resumed) = .ok [credit] ∧
      feeGrowthInside (nodeWorldN m) key side r = feeGrowthInside (nodeWorldN n) key side r +
        totalGrowth ([credit].filter fun c => decide (r.Contains c.tick)) := by
  have world := (callInputs_atUpdate view.frame view.finished view.start update).2
  have active : RunsAs manager made.message.context = true ∧ made.ranCode = true ∧
      succeeded made.result = true ∧ (calldataKey made.message.context.calldata 0).id = key.id :=
    ⟨view.runsAs, view.ranCode, view.success, by rw [view.calldata]; exact pool⟩
  refine ⟨?_, ?_⟩
  · have other : calldataSelector F.start.context.calldata ≠ selSwap :=
      fun isSwap => (show selDonate ≠ selSwap by decide +kernel) (selector.symm.trans isSwap)
    have reads : readsPoolIn made (did F.run) = nodeWorldN u := by
      rw [readsPoolIn_of_beforeSel
        (beforeSelOf_eq_donate (by rw [view.calldata]; exact selector))]
      exact world
    unfold itemCredits callCredits
    dsimp only
    rw [ite_eq_left active, reads, view.calldata, ite_eq_right other, ite_eq_left selector, donated]
  · by_cases inRange : r.Contains credit.tick
    · rw [ite_eq_left inRange] at growth
      rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq]; exact inRange), List.filter_nil]
      change _ = _ + (credit.growth + 0)
      rw [U256.add_zero, ← toU256_toNat credit.growth]
      exact growthInside_add_of_mod growth
    · rw [ite_eq_right inRange] at growth
      rw [List.filter_cons_of_neg (by rw [decide_eq_true_eq]; exact inRange), List.filter_nil]
      change _ = _ + (0 : U256)
      exact growthInside_add_of_mod growth

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Proof

/-- The pool books at a failed child's entry and at its caller's resumed state are the books
from immediately before the call. No books from the child's execution are needed. -/
theorem failedChild_poolBooks {n : Frame.Run.Node} {f : Frame} {cr : Frame.Running}
    {raw : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State} {S : List Bytes} {G : Ghost}
    (head : n.head = .callRan f cr raw pc s) (failed : Frame.settlementCommits f raw = false)
    (coded : (n.start.state.world.state.get manager).code.size ≠ 0)
    (books : RelOn S n.start.state.world G) :
    RelOn S cr.state.world G ∧ RelOn S s.world G := by
  have entry := callRan_entry_words (a := manager) head coded
  have restored := undo_world_all n f cr raw pc s head failed
  exact ⟨relOn_sload entry.1 books, relOn_of_storageUnchanged (restored.2 manager).1 books⟩

/-- A root's failed settlement restores the prepared checkpoint. Its call-entry books come
from the same checkpoint by the entry rule. -/
theorem failedRoot_poolBooks {root : TopLevel.Execution} {S : List Bytes} {G : Ghost}
    (entry : enter root.frame = .run root.running)
    (failed : Frame.settlementCommits root.frame root.outcome = false)
    (account : root.frame.checkpoint.world.state.Protected manager)
    (target : root.frame.message.kind = .call ∨ root.frame.message.context.recipient ≠ manager)
    (books : RelOn S root.frame.checkpoint.world G) :
    RelOn S root.running.state.world G ∧ RelOn S (settledWorld root) G := by
  have kept := (enter_keeps manager root.frame account target).1 root.running entry
  refine ⟨relOn_sload kept.sload_eq books, ?_⟩
  rw [settledWorld_of_not_commits failed]
  exact books

/-- A retained child's exit books carry through resumption at the caller. -/
theorem return_poolBooks {n : Frame.Run.Node} {f : Frame} {cr : Frame.Running}
    {raw : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State} {S : List Bytes} {G : Ghost}
    {e : Frame.Exit}
    (head : n.head = .callRan f cr raw pc s) (exited : raw = .ok e)
    (commits : Frame.settlementCommits f raw = true)
    (target : f.message.kind = .call ∨ f.message.context.recipient ≠ manager)
    (books : RelOn S e.state.world G) : RelOn S s.world G := by
  have kept := (return_keeps manager n f cr raw pc s head).1 e exited commits target
  exact relOn_of_storageUnchanged kept.storage books

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Proof

/-- An actual manager frame of a recorded root has the bytecode walk's entry, size and
recipient facts. Its executing code is supplied by the history's code invariant. -/
theorem managerFrameInputs_of_root {hist : History} (forks : UnderManagerForks hist)
    {block : Block.Run hist.cfg} (recorded : block ∈ hist.runs)
    {root : TopLevel.Execution} (inBlock : root ∈ block.body.executions) {F : Frame.Run.Node}
    (inRoot : F ∈ root.run.frames) (runsAs : RunsAs manager F.start.context = true)
    (code : F.start.context.code = managerCode) :
    ManagerFrame F ∧ FrameSized F ∧ RecipientOK F.start ∧ AllStaticProtectedKept F := by
  obtain ⟨entered, noGas, calldata, replies⟩ := hist.root_frame_inputs forks.noStateGas recorded inBlock inRoot
  refine ⟨⟨runsAs, code, entered, noGas⟩, ⟨calldata.trans (by decide), replies⟩, ?_, allStaticProtectedKept F⟩
  simp only [Frame.Run.frames, List.mem_map, List.mem_filter] at inRoot
  obtain ⟨v, ⟨visited, _⟩, rfl⟩ := inRoot
  exact visits_recipientOK root.running root.outcome root.run
    (roots_recipientOK block root inBlock) v visited

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof

private theorem managerCode_block {cfg : ChainConfig} (block : Block.Run cfg)
    (noGas : block.fork.ruleSet.stateGas = none) (initial : block.parent.state.getCode manager = managerCode) :
    block.post.state.getCode manager = managerCode ∧ ∀ root ∈ block.body.executions, RootCodeAt root manager managerCode := by
  refine carryBlock (At := fun state => state.getCode manager = managerCode)
    (Seen := fun root => RootCodeAt root manager managerCode) block initial ?_
  intro before op record after accepted code
  let ctx := initBlockContext block.fork block.parent block.block.header
  have blockNoGas : ctx.rules.stateGas = none := noGas
  have seen (root : TopLevel.Execution) (entered : record.execution? = some root) :
      RootCodeAt root manager managerCode :=
    stepRun_root_code (block := ctx) managerCode_size_ne Owed.managerCode_not_designator blockNoGas code accepted entered
  refine ⟨(stepRun_code_noDeletion (block := ctx) managerCode_size_ne Owed.managerCode_not_designator blockNoGas code accepted ?_).1, seen⟩
  intro root entered visit inRoot recipient
  exact (code_in_root (seen root entered) inRoot (beq_iff_eq.mpr recipient)).2.1

/-- The deployed manager code persists at block ends after the starting account proof and
supplies the corresponding code observations in the recorded roots. -/
theorem managerCodeFromFresh {hist : History} (forks : UnderManagerForks hist)
    {k : Nat} (fresh : FreshAtBlockEnd hist k) :
    ∀ n (hn : n < hist.runs.length), k ≤ n →
      hist.runs[n].post.state.getCode manager = managerCode ∧
        (k < n → ∀ root ∈ hist.runs[n].body.executions, RootCodeAt root manager managerCode) := by
  obtain ⟨hk, freshState⟩ := fresh
  exact (carryHistoryFromEnd (At := fun state => state.getCode manager = managerCode)
    (Seen := fun root => RootCodeAt root manager managerCode) hist.isHistory
    (fun block recorded => managerCode_block block (forks.noStateGas block recorded)) k hk freshState.1).2

/-- At a root after the starting block, every entered manager frame meets the manager walk's
code, entry, size, recipient and static-call requirements. -/
theorem managerFrameInputs_afterFresh {hist : History} (forks : UnderManagerForks hist)
    {k n : Nat} (hn : n < hist.runs.length) (fresh : FreshAtBlockEnd hist k) (after : k < n)
    {root : TopLevel.Execution} (inBlock : root ∈ hist.runs[n].body.executions)
    {F : Frame.Run.Node} (inRoot : F ∈ root.run.frames) (runsAs : RunsAs manager F.start.context = true) :
    ManagerFrame F ∧ FrameSized F ∧ RecipientOK F.start ∧ AllStaticProtectedKept F := by
  have rootCode := (managerCodeFromFresh forks fresh n hn (Nat.le_of_lt after)).2 after root inBlock
  have fromVisit := inRoot
  simp only [Frame.Run.frames, List.mem_map, List.mem_filter] at fromVisit
  obtain ⟨visit, ⟨visited, _⟩, rfl⟩ := fromVisit
  exact managerFrameInputs_of_root forks (List.getElem_mem _) inBlock inRoot runsAs
    (code_in_root rootCode visited runsAs).1

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Proof

/-- Earlier starts of a retained frame already have books over the same seed list. The
walk may in particular use that list whenever its antecedent refers to any seed list. -/
theorem priorStartsRelated_of_fixedBooks {F n : Frame.Run.Node} {S : List Bytes}
    (hashes : ∀ n₀, PriorFrameHashes F n₀ S)
    (carried : ∀ prev₀ n₀, SegStartDone F prev₀ n₀ → n ∈ Frame.Run.spine n₀.run →
      ∃ G, PriorKeepsPrice F n₀ S ∧ RelOn S (nodeWorldN n₀) G) :
    PriorStartsRelated F n := by
  intro prev₀ n₀ start reached
  obtain ⟨G, price, books⟩ := carried prev₀ n₀ start reached
  exact ⟨S, G, hashes n₀, price, books, fun listed _ => listed S (hashes n)⟩

private theorem includeTrackedSegment {S localInputs : List Bytes} {w : World}
    (apart : PreApart (S ++ constantPres)) (tracked : ∀ pre ∈ localInputs, pre ∈ S) :
    PreApart (S ++ localInputs ++ constantPres) ∧ FreshZero S localInputs w := by
  refine ⟨preApart_sub apart ?_, fun pre inside absent => (absent (tracked pre inside)).elim⟩
  intro pre member
  rcases List.mem_append.mp member with priorOrLocal | constant
  · exact List.mem_append_left _ ((List.mem_append.mp priorOrLocal).elim id (tracked pre))
  · exact List.mem_append_right _ constant

/-- The deployed segment keeps the range's fee counter when it is not the range's swap or
donation update. The retained history has already listed all this segment's hash inputs. -/
theorem feeGrowth_nonUpdate {F n m : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {G : Ghost} {key : PoolKey} {r : TickRange} {side : Side}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (staticKept : AllStaticProtectedKept F) (sized : FrameSized F)
    (start : SegStartAt F prev n) (finish : SegEndN n m)
    (prior : PriorFrameHashes F n S) (coded : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (apart : PreApart (S ++ constantPres)) (tracked : ∀ pre ∈ segPreN n m, pre ∈ S)
    (books : RelOn S (nodeWorldN n) G) (other : ¬ IsUpdateSegment F prev n key)
    (idListed : key.idPre ∈ S) (poolListed : poolPre key ∈ S)
    (loListed : tickPre key r.lo ∈ S) (hiListed : tickPre key r.hi ∈ S)
    (atStart : 0 < (tickInfo (nodeWorldN n) key r.lo).liquidityGross ∧
      0 < (tickInfo (nodeWorldN n) key r.hi).liquidityGross)
    (atEnd : 0 < (tickInfo (nodeWorldN m) key r.lo).liquidityGross ∧
      0 < (tickInfo (nodeWorldN m) key r.hi).liquidityGross) :
    feeGrowthInside (nodeWorldN m) key side r = feeGrowthInside (nodeWorldN n) key side r := by
  obtain ⟨segmentApart, fresh⟩ := includeTrackedSegment (w := nodeWorldN n) apart tracked
  have unchanged := growthFrame_of_swap_modify growthFrameAt_swapCase growthFrameAt_modifyCase
    F S prev n m G frame finished staticKept sized start finish prior coded segmentApart fresh books
    key r side.idx other (mem_poolKeysOf_iff.mpr ⟨idListed, poolListed⟩)
    poolListed loListed hiListed atStart.1 atStart.2 atEnd.1 atEnd.2
  exact congrArg Nat.toU256 unchanged

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PoolManager

/-- The deployed swap segment yields the native call item's credits and wrapped fee-counter
change. Both the entry and the update use the retained frame's fixed seed list. -/
theorem swapSegment_itemCredits {F n m u : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {made : Call} {resumed : World} {S : List Bytes} {G G₀ : Ghost}
    {key : PoolKey} {side : Side} {r : TickRange}
    (view : ManagerCallOnView made F) (recipient : RecipientOK F.start) (sized : FrameSized F)
    (selector : calldataSelector F.start.context.calldata = selSwap) (pool : (frameKey F).id = key.id)
    (start : IsUpdateStart F selBeforeSwap prev n) (finish : SegEndN n m)
    (update : updateNode F selBeforeSwap = some u)
    (apart : PreApart (S ++ constantPres)) (tracked : ∀ pre ∈ segPreN F m, pre ∈ S)
    (idListed : key.idPre ∈ S) (poolListed : poolPre key ∈ S)
    (loListed : tickPre key r.lo ∈ S) (hiListed : tickPre key r.hi ∈ S)
    (books : RelOn S (nodeWorldN n) G) (entryBooks : RelOn S (nodeWorldN F) G₀)
    (loLive : 0 < (tickInfo (nodeWorldN n) key r.lo).liquidityGross)
    (hiLive : 0 < (tickInfo (nodeWorldN n) key r.hi).liquidityGross) :
    ∃ credits, itemCredits key side (.call made (did F.run) resumed) = .ok credits ∧
      feeGrowthInside (nodeWorldN m) key side r = feeGrowthInside (nodeWorldN n) key side r +
        totalGrowth (credits.filter fun c => decide (r.Contains c.tick)) := by
  obtain ⟨segmentApart, fresh⟩ := includeTrackedSegment (w := nodeWorldN F) apart tracked
  obtain ⟨q, decoded, res, swapped, growth⟩ := swap_segment swapRefines fee_swapKeyHashed keyOfPre_holds
    F S S S prev n m u G G₀ key r view.frame recipient view.finished (allStaticProtectedKept F) sized
    selector pool start finish update segmentApart fresh idListed loListed hiListed
    idListed poolListed loListed hiListed books idListed poolListed entryBooks loLive hiLive
  exact swapItem_atUpdate view selector pool update decoded swapped (growth side.idx)

/-- The deployed donation segment yields the native call item's single credit and wrapped
fee-counter change. -/
theorem donateSegment_itemCredits {F n m u : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {made : Call} {resumed : World} {S : List Bytes} {key : PoolKey} {side : Side} {r : TickRange}
    (view : ManagerCallOnView made F) (recipient : RecipientOK F.start) (sized : FrameSized F)
    (selector : calldataSelector F.start.context.calldata = selDonate) (pool : (frameKey F).id = key.id)
    (start : IsUpdateStart F selBeforeDonate prev n) (finish : SegEndN n m)
    (update : updateNode F selBeforeDonate = some u)
    (apart : PreApart (S ++ constantPres)) (tracked : ∀ pre ∈ segPreN F m, pre ∈ S)
    (loListed : tickPre key r.lo ∈ S) (hiListed : tickPre key r.hi ∈ S) :
    ∃ credit, itemCredits key side (.call made (did F.run) resumed) = .ok [credit] ∧
      feeGrowthInside (nodeWorldN m) key side r = feeGrowthInside (nodeWorldN n) key side r +
        totalGrowth ([credit].filter fun c => decide (r.Contains c.tick)) := by
  obtain ⟨segmentApart, fresh⟩ := includeTrackedSegment (w := nodeWorldN F) apart tracked
  obtain ⟨credit, donated, growth⟩ := donate_segment donateRefines F S prev n m u key r
    view.frame recipient view.finished (allStaticProtectedKept F) sized selector pool start finish update
    segmentApart fresh loListed hiListed side.idx
  exact ⟨credit, donateItem_atUpdate view selector pool update donated growth⟩

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-- The observed items account for the counter change between two worlds. -/
def FeeSpan (key : PoolKey) (side : Side) (r : TickRange) (before after : World)
    (items : List Item) : Prop :=
  ∃ credits, collect (items.map (itemCredits key side)) = .ok credits ∧
    feeGrowthInside after key side r = feeGrowthInside before key side r +
      totalGrowth (credits.filter fun c => decide (r.Contains c.tick))

theorem FeeSpan.append {key : PoolKey} {side : Side} {r : TickRange}
    {before middle after : World} {left right : List Item}
    (first : FeeSpan key side r before middle left) (second : FeeSpan key side r middle after right) :
    FeeSpan key side r before after (left ++ right) := by
  obtain ⟨lc, collectedLeft, next⟩ := first
  obtain ⟨rc, collectedRight, last⟩ := second
  refine ⟨lc ++ rc, ?_, ?_⟩
  · rw [List.map_append]
    exact collect_append collectedLeft collectedRight
  · rw [List.filter_append, totalGrowth_append, last, next, Blanc.Lift.WordBits.U256.add_assoc]

private def operationItems (record : Body.OperationResult) : List Item :=
  match record.execution? with
  | some root => everywhere [executionDid root]
  | none => []

private theorem feeSpan_recordedBody {key : PoolKey} {side : Side} {r : TickRange} {ctx : BlockContext}
    {At : State → Prop} {before after : Body.InterimResult} {ops : List BodyOperation} {records : List Body.OperationResult}
    (executed : Body.runRecorded ctx before ops = .ok ⟨records, after⟩)
    (preserve : ∀ {before after : Body.InterimResult} {op record},
      Body.stepRecorded ctx before op = .ok (record, after) → record ∈ records → At before.state →
        At after.state ∧ FeeSpan key side r (stateWorld before.state) (stateWorld after.state) (operationItems record))
    (initial : At before.state) :
    At after.state ∧ FeeSpan key side r (stateWorld before.state) (stateWorld after.state)
      ((records.filterMap Body.OperationResult.execution?).flatMap fun root => everywhere [executionDid root]) := by
  induction ops generalizing before records with
  | nil =>
    rw [Body.runRecorded] at executed
    cases executed
    refine ⟨initial, [], rfl, ?_⟩
    change _ = _ + (0 : U256)
    exact (U256.add_zero _).symm
  | cons op remaining ih =>
    rw [Body.runRecorded] at executed
    obtain ⟨⟨record, next⟩, accepted, following⟩ := Except.bind_eq_ok executed
    obtain ⟨⟨later, final⟩, followed, result⟩ := Except.bind_eq_ok following
    cases result
    obtain ⟨mid, firstSpan⟩ := preserve accepted List.mem_cons_self initial
    obtain ⟨last, restSpan⟩ := ih followed (fun ran member => preserve ran (List.mem_cons_of_mem _ member)) mid
    have combined := firstSpan.append restSpan
    refine ⟨last, ?_⟩
    cases entered : record.execution? with
    | none =>
      simpa only [operationItems, entered, List.filterMap_cons, List.nil_append] using combined
    | some root =>
      simpa only [operationItems, entered, List.filterMap_cons, List.flatMap_cons] using combined

/-- The exact credits of an accepted block are the contributions of its recorded operations
in order, evaluated between the parent and committed block states. -/
theorem feeSpan_recordedBlock {cfg : ChainConfig} (block : Block.Run cfg)
    {key : PoolKey} {side : Side} {r : TickRange} {At : State → Prop}
    (initial : At block.parent.state)
    (preserve : ∀ {before after : Body.InterimResult} {op record},
      Body.stepRecorded (initBlockContext block.fork block.parent block.block.header) before op =
        .ok (record, after) → record ∈ block.body.operationResults → At before.state →
        At after.state ∧ FeeSpan key side r (stateWorld before.state) (stateWorld after.state) (operationItems record)) :
    FeeSpan key side r (stateWorld block.parent.state) (stateWorld block.post.state)
      (everywhere (blockDid block)) := by
  have accepted := block.run_eq
  unfold Block.runBodyRecorded at accepted
  obtain ⟨decoded, _, accepted⟩ := Except.bind_eq_ok accepted
  obtain ⟨⟨records, final⟩, executed, accepted⟩ := Except.bind_eq_ok accepted
  have body := (Except.ok.inj accepted).symm
  have post := block.post_state
  rw [body] at post
  change final.state = block.post.state at post
  obtain ⟨_, folded⟩ := feeSpan_recordedBody (key := key) (side := side) (r := r)
    (ctx := initBlockContext block.fork block.parent block.block.header)
    (before := Body.InterimResult.init block.parent.state) (after := final) (records := records)
    executed (fun ran member => preserve ran (by rw [body]; exact member)) initial
  change FeeSpan key side r (stateWorld block.parent.state) (stateWorld final.state)
    ((records.filterMap Body.OperationResult.execution?).flatMap fun root => everywhere [executionDid root]) at folded
  rw [blockDid, everywhere_roots, Block.BodyRecord.executions, body, ← post]
  exact folded

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Proof

/-- Facts available on entry to any frame descended from a recorded root after deployment. -/
structure FrameEntryFacts (F : Frame.Run.Node) : Prop where
  entered : F.start.Entered
  noStateGas : F.start.context.block.rules.stateGas = none
  calldata : F.start.context.calldata.length < 2 ^ 63
  recipient : RecipientOK F.start
  stored : F.start.state.world.state.getCode manager = managerCode
  executes : F.start.context.recipient = manager → F.start.context.code = managerCode

/-- A recorded root starts with the entry facts for walking its call tree. -/
theorem FrameEntryFacts.ofRoot {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {root : TopLevel.Execution} (inBlock : root ∈ block.body.executions)
    (code : RootCodeAt root manager managerCode) :
    FrameEntryFacts ⟨root.running, root.outcome, root.run⟩ := by
  have member : root ∈ hist.executions := List.mem_flatMap_of_mem inHistory inBlock
  exact ⟨(hist.executions_run_entered root member).2, code.noStateGas,
    hist.executions_calldata_length_lt_two_pow_63 member, roots_recipientOK block root inBlock,
    code.entry, code.executes⟩

/-- The manager's nonempty runtime code remains in storage at each call site of the frame. -/
theorem FrameEntryFacts.spineCode {F w : Frame.Run.Node} (facts : FrameEntryFacts F)
    (inSpine : w ∈ Frame.Run.spine F.run) : w.start.state.world.state.getCode manager = managerCode := by
  obtain ⟨v, rfl, visited⟩ := spine_event_exists inSpine
  exact (frame_events_keep_code F.run managerCode_size_ne facts.stored [] true true [] 0).2
    (.visit v) visited 0 true []

/-- Actual child entry preserves the facts needed at the next level of the call tree. -/
theorem FrameEntryFacts.childAt {F w : Frame.Run.Node} (facts : FrameEntryFacts F)
    (inSpine : w ∈ Frame.Run.spine F.run) {child : Frame} {p : Pending} {pc : Nat}
    {cr : Frame.Running} {out : Except Fault Frame.Exit} (run : Frame.Run cr (.exit out))
    (stepped : step w.start = .ok (.spawn child p pc)) (entered : enter child = .run cr) :
    FrameEntryFacts ⟨cr, out, run⟩ := by
  obtain ⟨v, atSite, event⟩ := spine_event_exists inSpine
  have visit : v ∈ Frame.Run.visits F.run := List.mem_filterMap.mpr ⟨.visit v, event, rfl⟩
  have gas : w.start.state.machine.gasMeasure < 2 ^ 63 :=
    atSite ▸ Frame.Run.visits_gasMeasure_lt F.run facts.entered visit
  have potential : Machine.memoryPotential w.start.state.machine < 2 ^ 63 :=
    atSite ▸ (Frame.Run.visits_memoryPotential_le F.run facts.noStateGas visit).trans_lt
      (Blanc.Chain.entered_memoryPotential_lt facts.entered)
  have callerNoGas : w.start.context.block.rules.stateGas = none := by
    rw [spine_context F.run w inSpine]
    exact facts.noStateGas
  have stored := facts.spineCode inSpine
  have nonempty : (w.start.state.world.state.get manager).code.size ≠ 0 := by
    change (w.start.state.world.state.getCode manager).size ≠ 0
    rw [stored]
    exact managerCode_size_ne
  have safe := code_spine_safe facts.entered.pc facts.executes w inSpine
  refine ⟨step_spawn_enter_entered stepped entered gas, ?_, ?_,
    child_recipientOK stepped (spine_recipientOK facts.recipient inSpine) entered,
    ((enter_code stepped nonempty).1 cr entered).trans stored, ?_⟩
  · rw [(step_spawn_enter_context stepped entered).1]
    exact callerNoGas
  · rw [Frame.enter_run_context entered]
    exact step_spawn_calldata_length_lt_two_pow_63 stepped callerNoGas potential
  · rw [Frame.enter_run_context entered]
    intro runsAs
    exact spawn_code_at_recipient stepped callerNoGas runsAs managerCode_size_ne stored
      Owed.managerCode_not_designator (fun h => (safe h).2.2) (fun h => (safe h).2.1)

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PoolManager

theorem FrameEntryFacts.spineHasCode_core {F w : Frame.Run.Node} (facts : FrameEntryFacts F)
    (inSpine : w ∈ Frame.Run.spine F.run) : (w.start.state.world.state.get manager).code.size ≠ 0 := by
  change (w.start.state.world.state.getCode manager).size ≠ 0
  rw [facts.spineCode inSpine]
  exact managerCode_size_ne

private theorem doneResult_unlocked {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    {out : Bytes} {gas : Nat} {sg : StateGasMeter} {world : World} {sub : Substate} {trail : Trail}
    (stepped : step r = .ok (.spawn f p pc))
    (entered : enter f = .done (.ok (.success out gas sg world sub trail)))
    (code : (r.state.world.state.get manager).code.size ≠ 0)
    (unlocked : Unlocked r.state.world) : Unlocked world := by
  obtain ⟨transient, accounts⟩ := spawn_checkpoint_accounts stepped
  have protectedManager : f.checkpoint.world.state.Protected manager :=
    protected_of_code ((accounts manager).2.1.symm ▸ code)
  have kept := (enter_keeps manager f protectedManager (create_recipient_ne stepped code)).2
    out gas sg world sub trail entered
  unfold Unlocked at unlocked ⊢
  rw [kept.tload_eq unlockedSlot, tload, transient]
  exact unlocked

private theorem spine_unlocked_of_edges {F : Frame.Run.Node}
    (initial : Unlocked F.start.state.world)
    (edge : ∀ w ∈ Frame.Run.spine F.run, ∀ n, w.parentNext = some n →
      Unlocked (nodeWorldN w) → Unlocked (nodeWorldN n)) :
    ∀ n ∈ Frame.Run.spine F.run, Unlocked (nodeWorldN n) := by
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

/-- Lock preservation across settled child results and the corresponding caller resumptions. -/
private def SpineCallsKeepUnlocked (F : Frame.Run.Node) : Prop :=
  ∀ w ∈ Frame.Run.spine F.run, IsCallNode w = true →
    (∀ sp out gas sg world sub trail, nodeSpawn w = some sp →
      sp.result = .ok (.success out gas sg world sub trail) →
      Unlocked (nodeWorldN w) → Unlocked world) ∧
    (∀ next, w.parentNext = some next → Unlocked (nodeWorldN w) → Unlocked (nodeWorldN next))

private theorem finishNode_managerKept {F w : Frame.Run.Node} (facts : FrameEntryFacts F)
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

private theorem finishNode_unlocked {F w : Frame.Run.Node} (facts : FrameEntryFacts F)
    (inSpine : w ∈ Frame.Run.spine F.run) (finishes : IsFinishNode w = true)
    (unlocked : Unlocked (nodeWorldN w)) {e : Frame.Exit} (exited : F.exit = .ok e) :
    Unlocked e.state.world := by
  have kept := finishNode_managerKept facts inSpine finishes exited
  unfold Unlocked
  rw [kept.tload_eq unlockedSlot]
  exact unlocked

private theorem retainedFrame_unlocked {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset) :
    ∀ F : Frame.Run.Node, FrameEntryFacts F → Frame.rawFinished F.exit = true →
      (∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block)) →
      SpineCallsKeepUnlocked F ∧
        (Unlocked F.start.state.world → ∀ e, F.exit = .ok e → Unlocked e.state.world) := by
  intro F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
    intro facts finished retained
    have calls : SpineCallsKeepUnlocked F := by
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
          exact doneResult_unlocked stepped (entered.trans (congrArg Frame.Entry.done success)) code unlocked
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
          have childRetained : ∀ item ∈ everywhere (did child), item ∈ everywhere (blockDid block) := by
            intro item seen
            exact retained _ (everywhere_of_spine F.run inSpine item
              (everywhere_of_keptChild stepped entered child returned rest
                (by simp only [success, succeeded]) item seen))
          have entersUnlocked : Unlocked c.start.state.world := by
            unfold Unlocked at unlocked ⊢
            rw [(callRan_entry_words (a := manager) head code).2.1 unlockedSlot]
            exact unlocked
          obtain ⟨e, rawExit, settledResult⟩ := Except.bind_eq_ok success
          have exitsUnlocked := (ih c smaller childEntry (Frame.finished_of_settlementCommits commits)
            childRetained).2 entersUnlocked e rawExit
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
    refine finishNode_unlocked facts lastMem finishes ?_ exited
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
      have apart : PreApart ((Frame.Run.spine F.run).filterMap (fun w => hashedAt? (bare w)) ++ constantPres) := by
        apply separated.preApart
        intro pre mem
        rcases List.mem_append.mp mem with hashed | constant
        · obtain ⟨w, inSpine, produced⟩ := List.mem_filterMap.mp hashed
          exact List.mem_append_left _ (List.mem_append_left _
            (spine_hashes_mem_managerHashed inHistory retained running w inSpine pre produced))
        · exact List.mem_append_right _ constant
      refine managerFrame_finishUnlocked frame finished (facts.calldata.trans (by decide)) apart initial ?_
        last lastMem finishes
      intro w onSpine ⟨op, opcode⟩ unlocked next resumes
      refine callCases onSpine resumes unlocked fun pc s head _ => ?_
      unfold nodeWorldN Unlocked tload at unlocked ⊢
      rw [parentNext_message_next_transient opcode head resumes]
      exact unlocked
    · refine spine_unlocked_of_edges initial (fun w onSpine next resumes unlocked => ?_) last lastMem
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

/-- The recorded successful call tree supplies the lock premise of each segment in its spine. -/
theorem retainedSegment_priorUnlock {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    {F n : Frame.Run.Node} {prev : Option Frame.Run.Node} (facts : FrameEntryFacts F)
    (finished : Frame.rawFinished F.exit = true)
    (retained : ∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block))
    (start : SegStartDone F prev n) : PriorCallsKeepUnlocked F prev n := by
  intro w before isCall
  have inSpine : w ∈ Frame.Run.spine F.run := by
    rcases before with ⟨earlier, eq, mem⟩ | ⟨_, rfl⟩
    · rw [eq]
      exact List.mem_append_left _ mem
    · exact start.mem
  exact (retainedFrame_unlocked inHistory separated F facts finished retained).1 w inSpine isCall

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Proof Blanc.Lift

/-- A segment on the spine of a retained frame reaches another call or a finishing instruction. -/
theorem retainedSegment_hasEnd {F n : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (finished : Frame.rawFinished F.exit = true) (start : SegStartDone F prev n) :
    ∃ m, SegEndN n m := by
  obtain ⟨_, exitEq, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F n).mpr (start.mem)
  have atZero : (Frame.Run.spine n.run)[0]? = some n := by
    rcases n with ⟨r, out, run⟩
    exact spine_zero run
  obtain ⟨k, segment⟩ := exists_segEnd (F := n) atZero (exitEq ▸ finished)
  obtain ⟨m, atEnd, _, _⟩ := segment.2.1
  obtain ⟨_, _, _, endAt, _, _, _, _⟩ := segment_nodes n 0 k n m atZero atEnd (Or.inl rfl) segment
  exact ⟨m, endAt⟩

/-- After a segment's call boundary, an immediate reply begins a segment at that call and
a running child begins one at the resumed caller. In both cases the remaining spine is shorter. -/
theorem retainedSegment_nextStart {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (finished : Frame.rawFinished F.exit = true)
    (start : SegStartDone F prev n) (endAt : SegEndN n m) (call : IsCallNode m = true) :
    ∃ u, SegStartDone F (some m) u ∧
      ((u = m ∧ IsDoneCall m = true) ∨ (m.parentNext = some u ∧ IsRanCall m = true)) ∧
      (Frame.Run.spine u.run).length < (Frame.Run.spine n.run).length := by
  have inSpine : m ∈ Frame.Run.spine F.run :=
    Blanc.Lift.UniswapV4.PoolManager.mem_spine_trans (start.mem) endAt.1
  obtain ⟨k, atEnd⟩ := List.mem_iff_getElem?.mp endAt.1
  have length := spine_drop_length n.run atEnd
  by_cases done : IsDoneCall m = true
  · refine ⟨m, Or.inr (Or.inr ⟨rfl, inSpine, done⟩), Or.inl ⟨rfl, done⟩, ?_⟩
    have nonzero : k ≠ 0 := by
      intro zero
      subst k
      have atZero : (Frame.Run.spine n.run)[0]? = some n := by
        rcases n with ⟨r, out, run⟩
        exact spine_zero run
      have same := Option.some.inj (atEnd.symm.trans atZero)
      rw [endAt.2.2.1 same] at done
      cases done
    have bound := (List.getElem?_eq_some_iff.mp atEnd).1
    omega
  · obtain ⟨_, exitEq, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F m).mpr inSpine
    have mFinishes : Frame.rawFinished m.exit = true := exitEq ▸ finished
    rcases m with ⟨r, out, run⟩
    cases run with
    | halt | next => cases call
    | callDone => exact (done rfl).elim
    | callDoneEnd stepped entered returned | callRanEnd stepped entered _ returned =>
      change Frame.rawFinished _ = true at mFinishes
      rw [resumeCaller_error_raw returned] at mFinishes
      cases mFinishes
    | callRan stepped entered child returned rest =>
      let u : Frame.Run.Node := ⟨_, _, rest⟩
      have resumes : (Frame.Run.Node.mk r out (.callRan stepped entered child returned rest)).parentNext = some u := rfl
      refine ⟨u, Or.inr (Or.inl ⟨_, rfl, inSpine, rfl, resumes⟩), Or.inr ⟨resumes, rfl⟩, ?_⟩
      rw [spine_of_parentNext_some resumes, List.length_cons] at length
      omega

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Proof Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager (mem_spine_trans)

/-- Advancing past the segment's end adds exactly the next start to the prefix of starts
already visited. This lets the walk carry the related ghosts it has already established. -/
theorem retainedSegment_priorStart {F n m u x : Frame.Run.Node}
    {prev prevX : Option Frame.Run.Node} (start : SegStartDone F prev n) (endAt : SegEndN n m)
    (advance : (u = m ∧ IsDoneCall m = true) ∨ (m.parentNext = some u ∧ IsRanCall m = true))
    (startX : SegStartDone F prevX x) (reaches : u ∈ Frame.Run.spine x.run) :
    n ∈ Frame.Run.spine x.run ∨ x = u := by
  by_cases already : n ∈ Frame.Run.spine x.run
  · exact Or.inl already
  by_cases same : x = u
  · exact Or.inr same
  exfalso
  have nMem := start.mem
  have mMem := mem_spine_trans nMem endAt.1
  have xMem := startX.mem
  have afterN := (spine_mem_ordered nMem xMem).resolve_right already
  have beforeEnd {y : Frame.Run.Node} (yMem : y ∈ Frame.Run.spine F.run)
      (reaches : u ∈ Frame.Run.spine y.run) (other : y ≠ u) : m ∈ Frame.Run.spine y.run := by
    rcases advance with ⟨rfl, _⟩ | ⟨resumes, _⟩
    · exact reaches
    · rcases spine_mem_ordered yMem mMem with earlier | later
      · exact earlier
      · rw [spine_of_parentNext_some resumes, List.mem_cons] at later
        rcases later with rfl | later
        · exact spine_self_mem y
        · exact (other (spine_mem_antisymm later reaches)).elim
  rcases startX with ⟨_, rfl⟩ | ⟨c, _, cMem, ran, resumes⟩ | ⟨_, _, done⟩
  · exact already nMem
  · have cBeforeX : x ∈ Frame.Run.spine c.run := by
      rw [spine_of_parentNext_some resumes]
      exact List.mem_cons_of_mem _ (spine_self_mem x)
    have afterN : c ∈ Frame.Run.spine n.run := by
      rcases spine_mem_ordered nMem cMem with earlier | later
      · exact earlier
      · rw [spine_of_parentNext_some resumes, List.mem_cons] at later
        exact later.elim (fun eq => eq ▸ spine_self_mem n) (fun h => (already h).elim)
    have cBeforeU := mem_spine_trans cBeforeX reaches
    have cNeU : c ≠ u := fun eq => not_mem_next resumes (eq ▸ reaches)
    have cBeforeM := beforeEnd cMem cBeforeU cNeU
    by_cases atEnd : c = m
    · subst c
      rcases advance with ⟨_, done⟩ | ⟨after, _⟩
      · exact (isRanCall_isCallNode ran).2.symm.trans done |> Bool.noConfusion
      · exact same (Option.some.inj (resumes.symm.trans after))
    · rcases endAt.2.2.2 c afterN cBeforeM atEnd with quiet | ⟨_, done⟩
      · rw [(isRanCall_isCallNode ran).1, Bool.true_or] at quiet
        cases quiet
      · exact (isRanCall_isCallNode ran).2.symm.trans done |> Bool.noConfusion
  · have xBeforeM := beforeEnd xMem reaches same
    by_cases atEnd : x = m
    · subst x
      rcases advance with ⟨eq, _⟩ | ⟨_, ran⟩
      · exact same eq.symm
      · exact (isRanCall_isCallNode ran).2.symm.trans done |> Bool.noConfusion
    · rcases endAt.2.2.2 x afterN xBeforeM atEnd with quiet | ⟨eq, _⟩
      · rw [isDoneCall_isCall done, Bool.true_or] at quiet
        cases quiet
      · exact already (eq ▸ spine_self_mem n)

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager (mem_spine_trans)

/-- The initialized, tracked pools of the first world still have nonzero prices in the second. -/
def KeepsPoolPrices (S : List Bytes) (before after : World) : Prop :=
  ∀ key, poolPre key ∈ S → sqrtPrice before key ≠ 0 → sqrtPrice after key ≠ 0

/-- The books at the boundaries of each segment of a retained manager frame. -/
structure RelatedSegment (S : List Bytes) (F : Frame.Run.Node) (prev : Option Frame.Run.Node)
    (n m : Frame.Run.Node) : Prop where
  start : SegStartDone F prev n
  finish : SegEndN n m
  atStart : ∃ G, RelOn S (nodeWorldN n) G
  atEnd : ∃ G, RelOn S (nodeWorldN m) G

/-- The segments of a retained manager frame, from a start to the finishing instruction. -/
inductive RelatedSegments (S : List Bytes) (F : Frame.Run.Node) :
    Option Frame.Run.Node → Frame.Run.Node → Frame.Run.Node → Prop where
  | finish {prev n m} : RelatedSegment S F prev n m → IsFinishNode m = true →
      RelatedSegments S F prev n m
  | next {prev n m u last} : RelatedSegment S F prev n m →
      ((u = m ∧ IsDoneCall m = true) ∨ (m.parentNext = some u ∧ IsRanCall m = true)) →
      RelatedSegments S F (some m) u last → RelatedSegments S F prev n last

/-- **The manager's own segments carry the books, over any seed list.** The deployed manager's
segments carry the books and initialized prices to the finish of its spine and establish the books
at each segment boundary, for a seed list `S` that, with the manager's constants, is apart, that
holds the frame's hashes (`prior`, `current`), and along whose spine the earlier calls keep the
manager unlocked (`unlock`). Nothing is asked of where the frame was recorded:
`retainedManager_spineWalk` reads it for a frame of a block of a history. -/
theorem manager_spineWalk {S : List Bytes}
    {F : Frame.Run.Node} (facts : FrameEntryFacts F) (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (apart : PreApart (S ++ constantPres))
    (prior : ∀ n, PriorFrameHashes F n S)
    (current : ∀ prev n m, SegStartDone F prev n → ∀ pre ∈ segPreN n m, pre ∈ S)
    (unlock : ∀ prev n, SegStartDone F prev n → PriorCallsKeepUnlocked F prev n)
    (resumeBooks : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
      ∀ G, RelOn S (nodeWorldN m) G →
        ∃ G', RelOn S (nodeWorldN u) G' ∧ KeepsPoolPrices S (nodeWorldN m) (nodeWorldN u))
    {G : Ghost} (initial : RelOn S F.start.state.world G) :
    ∃ m ∈ Frame.Run.spine F.run, IsFinishNode m = true ∧
      ∃ G', RelOn S (nodeWorldN m) G' ∧ KeepsPoolPrices S F.start.state.world (nodeWorldN m) ∧
        RelatedSegments S F none F m := by
  have traverse : ∀ (len : Nat) (n : Frame.Run.Node) (prev : Option Frame.Run.Node), (Frame.Run.spine n.run).length = len → SegStartDone F prev n →
      (∀ prevX x, SegStartDone F prevX x → n ∈ Frame.Run.spine x.run →
        ∃ G, KeepsPoolPrices S F.start.state.world (nodeWorldN x) ∧ RelOn S (nodeWorldN x) G) →
      ∃ m ∈ Frame.Run.spine F.run, IsFinishNode m = true ∧
        ∃ G', RelOn S (nodeWorldN m) G' ∧ KeepsPoolPrices S F.start.state.world (nodeWorldN m) ∧
          RelatedSegments S F prev n m := by
    intro len
    induction len using Nat.strong_induction_on with
    | ind len ih =>
      intro n prev length start carried
      obtain ⟨G, price, books⟩ := carried prev n start (spine_self_mem n)
      obtain ⟨m, endAt⟩ := retainedSegment_hasEnd finished start
      have related : PriorStartsRelated F n :=
        priorStartsRelated_of_fixedBooks prior
          (fun prevX x startX reaches => by
            obtain ⟨GX, priceX, booksX⟩ := carried prevX x startX reaches
            exact ⟨GX, priceX _, booksX⟩)
      obtain ⟨GM, booksM, effect⟩ := (segmentRulesDone F).fixedSeeds frame finished
        (allStaticProtectedKept F) sized start endAt (prior n) (unlock prev n start) (price _) related
        facts.recipient (facts.spineHasCode_core (start.mem)) apart (current prev n m start) books
      have priceM : KeepsPoolPrices S F.start.state.world (nodeWorldN m) :=
        fun key listed nonzero => effect.priceKept key listed (price key listed nonzero)
      have mMem := mem_spine_trans (start.mem) endAt.1
      have segment : RelatedSegment S F prev n m := ⟨start, endAt, ⟨G, books⟩, ⟨GM, booksM⟩⟩
      by_cases call : IsCallNode m = true
      · obtain ⟨u, startU, advance, smaller⟩ := retainedSegment_nextStart finished start endAt call
        have nextBooks : ∃ GU, RelOn S (nodeWorldN u) GU ∧
            KeepsPoolPrices S F.start.state.world (nodeWorldN u) := by
          rcases advance with ⟨rfl, _⟩ | ⟨resumes, ran⟩
          · exact ⟨GM, booksM, priceM⟩
          · obtain ⟨GU, booksU, priceU⟩ := resumeBooks m mMem u resumes ran GM booksM
            exact ⟨GU, booksU, fun key listed nonzero => priceU key listed (priceM key listed nonzero)⟩
        obtain ⟨GU, booksU, priceU⟩ := nextBooks
        have nextCarried : ∀ prevX x, SegStartDone F prevX x → u ∈ Frame.Run.spine x.run →
            ∃ G, KeepsPoolPrices S F.start.state.world (nodeWorldN x) ∧ RelOn S (nodeWorldN x) G := by
          intro prevX x startX reaches
          rcases retainedSegment_priorStart start endAt advance startX reaches with before | rfl
          · exact carried prevX x startX before
          · exact ⟨GU, priceU, booksU⟩
        obtain ⟨last, member, finishes, GL, booksL, priceL, segments⟩ :=
          ih _ (length ▸ smaller) u (some m) rfl startU nextCarried
        exact ⟨last, member, finishes, GL, booksL, priceL, .next segment advance segments⟩
      · have last := endAt.2.1
        rw [Bool.eq_false_iff.mpr call, Bool.false_or] at last
        exact ⟨m, mMem, last, GM, booksM, priceM, .finish segment last⟩
  refine traverse _ F none rfl (Or.inl ⟨rfl, rfl⟩) ?_
  intro prevX x startX reaches
  have same := spine_mem_antisymm (startX.mem) reaches
  subst x
  exact ⟨G, fun _ _ h => h, initial⟩

/-- The deployed manager's own segments carry the books and initialized prices to the finish
of its spine and establish the books at each segment boundary: `manager_spineWalk` for a frame
of a block of a history. -/
theorem retainedManager_spineWalk {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    {F : Frame.Run.Node} (facts : FrameEntryFacts F) (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (retained : ∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block))
    (resumeBooks : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
      ∀ G, RelOn (managerHashed hist ++ listed) (nodeWorldN m) G →
        ∃ G', RelOn (managerHashed hist ++ listed) (nodeWorldN u) G' ∧
          KeepsPoolPrices (managerHashed hist ++ listed) (nodeWorldN m) (nodeWorldN u))
    {G : Ghost} (initial : RelOn (managerHashed hist ++ listed) F.start.state.world G) :
    ∃ m ∈ Frame.Run.spine F.run, IsFinishNode m = true ∧
      ∃ G', RelOn (managerHashed hist ++ listed) (nodeWorldN m) G' ∧
        KeepsPoolPrices (managerHashed hist ++ listed) F.start.state.world (nodeWorldN m) ∧
          RelatedSegments (managerHashed hist ++ listed) F none F m :=
  manager_spineWalk facts frame finished sized separated.preApart_listed
    (fun _ => priorFrameHashes_of_retained inHistory retained frame.runsAs listed)
    (fun _ _ _ start => segPreN_mem_managerHashed inHistory retained frame.runsAs listed start)
    (fun _ _ start => retainedSegment_priorUnlock inHistory separated facts finished retained start)
    resumeBooks initial

/-- The deployed manager's own segments carry the books and initialized prices to the finish
of its spine. A running child's actual resumption supplies the books across that boundary. -/
theorem retainedManager_spineBooks {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    {F : Frame.Run.Node} (facts : FrameEntryFacts F) (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (retained : ∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block))
    (resumeBooks : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
      ∀ G, RelOn (managerHashed hist ++ listed) (nodeWorldN m) G →
        ∃ G', RelOn (managerHashed hist ++ listed) (nodeWorldN u) G' ∧
          KeepsPoolPrices (managerHashed hist ++ listed) (nodeWorldN m) (nodeWorldN u))
    {G : Ghost} (initial : RelOn (managerHashed hist ++ listed) F.start.state.world G) :
    ∃ m ∈ Frame.Run.spine F.run, IsFinishNode m = true ∧
      ∃ G', RelOn (managerHashed hist ++ listed) (nodeWorldN m) G' ∧
        KeepsPoolPrices (managerHashed hist ++ listed) F.start.state.world (nodeWorldN m) := by
  obtain ⟨m, member, finishes, G', books, prices, _⟩ :=
    retainedManager_spineWalk inHistory separated facts frame finished sized retained resumeBooks initial
  exact ⟨m, member, finishes, G', books, prices⟩

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof Blanc.Lift

private theorem FrameEntryFacts.sized {F : Frame.Run.Node} (facts : FrameEntryFacts F) : FrameSized F :=
  ⟨facts.calldata.trans (by decide), frame_spine_reply_length_lt facts.noStateGas
    (Blanc.Chain.entered_memoryPotential_lt facts.entered)⟩

private theorem KeepsPoolPrices.of_words {S : List Bytes} {before after : World}
    (words : ∀ k, sload manager after k = sload manager before k) : KeepsPoolPrices S before after := by
  intro key _ nonzero
  simpa only [sqrtPrice, slot0, words] using nonzero

private theorem poolBooks_of_words {S : List Bytes} {before after : World} {G : Ghost}
    (words : ∀ k, sload manager after k = sload manager before k) (books : RelOn S before G) :
    ∃ G', RelOn S after G' ∧ KeepsPoolPrices S before after :=
  ⟨G, relOn_sload words books, KeepsPoolPrices.of_words words⟩

private theorem poolBooks_nonManagerSpine {S : List Bytes} {F : Frame.Run.Node} (facts : FrameEntryFacts F)
    (other : F.start.context.recipient ≠ manager)
    (resumeBooks : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
      ∀ G, RelOn S (nodeWorldN m) G →
        ∃ G', RelOn S (nodeWorldN u) G' ∧ KeepsPoolPrices S (nodeWorldN m) (nodeWorldN u))
    {G : Ghost} (initial : RelOn S F.start.state.world G) :
    ∀ m ∈ Frame.Run.spine F.run, ∃ G', RelOn S (nodeWorldN m) G' ∧
      KeepsPoolPrices S F.start.state.world (nodeWorldN m) := by
  intro m member
  obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp member
  clear member
  induction i generalizing m with
  | zero =>
    rcases F with ⟨r, out, run⟩
    rw [spine_zero run, Option.some.injEq] at atIndex
    subst m
    exact ⟨G, initial, fun _ _ nonzero => nonzero⟩
  | succ i ih =>
    have before : i < (Frame.Run.spine F.run).length :=
      Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp atIndex).1
    let w := (Frame.Run.spine F.run)[i]
    have atPrior : (Frame.Run.spine F.run)[i]? = some w := List.getElem?_eq_getElem before
    have onSpine := List.mem_of_getElem? atPrior
    have edge := spine_next F.run i w m atPrior atIndex
    obtain ⟨G', books, price⟩ := ih w atPrior
    have protect : w.start.state.world.state.Protected manager := protected_of_code (facts.spineHasCode_core onSpine)
    have after : ∃ G'', RelOn S (nodeWorldN m) G'' ∧ KeepsPoolPrices S (nodeWorldN w) (nodeWorldN m) := by
      rcases parentNext_head edge with ⟨pc, s, head, state⟩ | ⟨f, res, pc, s, head, _⟩ |
        ⟨f, cr, raw, pc, s, head, _⟩
      · have recipient : w.start.context.recipient ≠ manager := by
          rw [spine_context F.run w onSpine]
          exact other
        have kept := head_keeps manager w recipient protect
        unfold HeadKeeps at kept
        rw [head] at kept
        exact poolBooks_of_words (fun k => by
          change sload manager m.start.state.world k = _
          rw [state, kept.sload_eq k]
          rfl) books
      · have done : IsDoneCall w = true := by rw [IsDoneCall, head]
        exact poolBooks_of_words (parentNext_done_keeps done edge protect).sload_eq books
      · have ran : IsRanCall w = true := by rw [IsRanCall, head]
        exact resumeBooks w onSpine m edge ran G' books
    obtain ⟨G'', booksM, priceM⟩ := after
    exact ⟨G'', booksM, fun key listed nonzero => priceM key listed (price key listed nonzero)⟩

private theorem frame_resumeBooks {S : List Bytes} {P : Item → Prop} {F : Frame.Run.Node}
    (facts : FrameEntryFacts F)
    (good : ∀ item ∈ everywhere (did F.run), P item)
    (descend : ∀ c : Frame.Run.Node, Frame.Run.Node.lt c F → FrameEntryFacts c →
      Frame.rawFinished c.exit = true →
      (∀ item ∈ everywhere (did c.run), P item) →
      ∀ G, RelOn S c.start.state.world G →
        ∀ e, c.exit = .ok e →
          ∃ G', RelOn S e.state.world G' ∧ KeepsPoolPrices S c.start.state.world e.state.world) :
    ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
      ∀ G, RelOn S (nodeWorldN m) G →
        ∃ G', RelOn S (nodeWorldN u) G' ∧ KeepsPoolPrices S (nodeWorldN m) (nodeWorldN u) := by
  intro m onSpine u resumes ran GM atM
  have code := facts.spineHasCode_core onSpine
  rcases m with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd => cases resumes
  | next | callDone => cases ran
  | @callRan _ f pending pc cr raw state _ stepped entered child returned rest =>
    let m : Frame.Run.Node := ⟨r, out, .callRan stepped entered child returned rest⟩
    let c : Frame.Run.Node := ⟨cr, raw, child⟩
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at resumes
    subst u
    have head : m.head = .callRan f cr raw pc state := rfl
    by_cases commits : Frame.settlementCommits f raw = true
    · obtain ⟨bytes, gas, sg, world, sub, trail, success⟩ := Frame.settlementCommits_iff.mp commits
      have childOf : Frame.Run.Node.Sub c m := List.mem_cons_self
      have smaller : Frame.Run.Node.lt c F := by
        by_cases same : m = F
        · exact .single (same ▸ childOf)
        · exact Relation.TransGen.trans (.single childOf)
            (((Frame.Run.Node.prefix_iff_mem_spine F m).mpr onSpine).lt same)
      have childGood : ∀ item ∈ everywhere (did child), P item := by
        intro item seen
        exact good _ (everywhere_of_spine F.run onSpine item
          (everywhere_of_keptChild stepped entered child returned rest
            (by simp only [success, succeeded]) item seen))
      have entryWords := (callRan_entry_words (a := manager) head code).1
      obtain ⟨ex, rawExit, _⟩ := Except.bind_eq_ok success
      obtain ⟨G', books, prices⟩ := descend c smaller
        (facts.childAt onSpine child stepped entered) (Frame.finished_of_settlementCommits commits)
        childGood GM (relOn_sload entryWords atM) ex rawExit
      have kept := (return_keeps manager m f cr raw pc state head).1 ex rawExit commits
        (create_recipient_ne stepped code)
      exact ⟨G', relOn_sload kept.sload_eq books, fun key listed nonzero =>
        KeepsPoolPrices.of_words (S := S) kept.sload_eq key listed
          (prices key listed (KeepsPoolPrices.of_words (S := S) entryWords key listed nonzero))⟩
    · have undo := (undo_world_all m f cr raw pc state head (Bool.eq_false_iff.mpr commits)).2 manager
      exact poolBooks_of_words (fun k => by unfold nodeWorldN sload; rw [undo.1]) atM

/-- **Carry the books across a finished frame, over any seed list.** For a property `P` of what
code did that holds of everything the frame did (and so of everything a child it kept did), and a
spine walk (`walk`) that carries the books across a manager frame of which `P` holds: the books
at the frame's entry give books at its raw finish, and its initialized prices are kept. A child
that rolled back keeps the caller's books and contributes no execution to the induction.
`retainedFrame_poolBooks` reads it for a frame of a block of a history. -/
theorem frame_poolBooks {S : List Bytes} (P : Item → Prop)
    (walk : ∀ F : Frame.Run.Node, FrameEntryFacts F → ManagerFrame F → Frame.rawFinished F.exit = true →
      (∀ item ∈ everywhere (did F.run), P item) →
      (∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
        ∀ G, RelOn S (nodeWorldN m) G →
          ∃ G', RelOn S (nodeWorldN u) G' ∧ KeepsPoolPrices S (nodeWorldN m) (nodeWorldN u)) →
      ∀ G, RelOn S F.start.state.world G →
        ∃ m ∈ Frame.Run.spine F.run, IsFinishNode m = true ∧
          ∃ G', RelOn S (nodeWorldN m) G' ∧ KeepsPoolPrices S F.start.state.world (nodeWorldN m)) :
    ∀ F : Frame.Run.Node, FrameEntryFacts F → Frame.rawFinished F.exit = true →
      (∀ item ∈ everywhere (did F.run), P item) →
      ∀ G, RelOn S F.start.state.world G →
        ∀ e, F.exit = .ok e →
          ∃ G', RelOn S e.state.world G' ∧ KeepsPoolPrices S F.start.state.world e.state.world := by
  intro F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
    intro facts finished good G initial e exited
    have resumeBooks := frame_resumeBooks facts good ih
    have atFinish : ∃ m ∈ Frame.Run.spine F.run, IsFinishNode m = true ∧
        ∃ G', RelOn S (nodeWorldN m) G' ∧ KeepsPoolPrices S F.start.state.world (nodeWorldN m) := by
      by_cases asManager : F.start.context.recipient = manager
      · have frame : ManagerFrame F :=
          ⟨beq_iff_eq.mpr asManager, facts.executes asManager, facts.entered, facts.noStateGas⟩
        exact walk F facts frame finished good resumeBooks G initial
      · obtain ⟨m, atEnd, finishes⟩ := spine_last_finish F.run finished
        have member := List.mem_of_getLast? atEnd
        exact ⟨m, member, finishes, poolBooks_nonManagerSpine facts asManager resumeBooks initial m member⟩
    obtain ⟨m, inSpine, finishes, G', books, price⟩ := atFinish
    have kept := finishNode_managerKept facts inSpine finishes exited
    exact ⟨G', relOn_sload kept.sload_eq books, fun key listed nonzero =>
      KeepsPoolPrices.of_words (S := S) kept.sload_eq key listed (price key listed nonzero)⟩

/-- Carry the books from the entry to the raw finish of an actual retained frame:
`frame_poolBooks` for a frame of a block of a history. -/
theorem retainedFrame_poolBooks {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset) :
    ∀ F : Frame.Run.Node, FrameEntryFacts F → Frame.rawFinished F.exit = true →
      (∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block)) →
      ∀ G, RelOn (managerHashed hist ++ listed) F.start.state.world G →
        ∀ e, F.exit = .ok e →
          ∃ G', RelOn (managerHashed hist ++ listed) e.state.world G' ∧
            KeepsPoolPrices (managerHashed hist ++ listed) F.start.state.world e.state.world :=
  frame_poolBooks (· ∈ everywhere (blockDid block))
    (fun _ facts frame finished retained resumeBooks _ initial =>
      retainedManager_spineBooks inHistory separated facts frame finished facts.sized retained
        resumeBooks initial)

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof

/-- A recorded root carries the checkpoint's pool books to its settled world. A failed root
restores the checkpoint, and a successful root uses the induction over its retained call tree. -/
theorem recordedRoot_poolBooks {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    {root : TopLevel.Execution} (inBlock : root ∈ block.body.executions) (code : RootCodeAt root manager managerCode)
    (entry : enterWith root.frame root.frame.checkpoint = .run root.running) {G : Ghost}
    (initial : RelOn (managerHashed hist ++ listed) root.frame.checkpoint.world G) :
    ∃ G', RelOn (managerHashed hist ++ listed) (settledWorld root) G' ∧
      KeepsPoolPrices (managerHashed hist ++ listed) root.frame.checkpoint.world (settledWorld root) := by
  let S := managerHashed hist ++ listed
  by_cases commits : Frame.settlementCommits root.frame root.outcome = true
  · obtain ⟨out, gas, sg, world, sub, trail, success⟩ := Frame.settlementCommits_iff.mp commits
    have kept : succeeded root.settled = true := by
      change succeeded (root.outcome >>= settle root.frame) = true
      rw [success]
      rfl
    have codeSize : (root.frame.checkpoint.world.state.get manager).code.size ≠ 0 := by
      change (root.frame.checkpoint.world.state.getCode manager).size ≠ 0
      rw [code.checkpoint]
      exact managerCode_size_ne
    have entryKept := (enterWith_keeps_account manager root.frame root.frame.checkpoint
      (protected_of_code codeSize) code.depositOther).1
      root.running entry
    obtain ⟨ex, rawExit, settled⟩ := Except.bind_eq_ok success
    obtain ⟨G', books, prices⟩ := retainedFrame_poolBooks inHistory separated
      ⟨root.running, root.outcome, root.run⟩ (FrameEntryFacts.ofRoot inHistory inBlock code)
      (Frame.finished_of_settlementCommits commits) (everywhere_of_keptRoot inBlock kept)
      G (relOn_sload entryKept.sload_eq initial) ex rawExit
    have exitKept := (settle_world settled).2 manager code.depositOther
    have settledWorldEq : settledWorld root = world := by
      unfold settledWorld TopLevel.Execution.settled
      rw [success]
    rw [settledWorldEq]
    exact ⟨G', relOn_sload exitKept.sload_eq books, fun key listed nonzero =>
      KeepsPoolPrices.of_words (S := S) exitKept.sload_eq key listed
        (prices key listed (KeepsPoolPrices.of_words (S := S) entryKept.sload_eq key listed nonzero))⟩
  · rw [settledWorld_of_not_commits (Bool.eq_false_iff.mpr commits)]
    exact ⟨G, initial, fun _ _ nonzero => nonzero⟩

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof

/-- The deployed runtime and a related pool model at a recorded state boundary. -/
def PoolBooksAtState (S : List Bytes) (s : State) : Prop :=
  s.getCode manager = managerCode ∧ ∃ G, RelOn S (stateWorld s) G

/-- A recorded root has related books at entry and after settlement. -/
def PoolBooksAtRoot (S : List Bytes) (r : TopLevel.Execution) : Prop :=
  (∃ G, RelOn S r.running.state.world G) ∧ ∃ G', RelOn S (settledWorld r) G'

private theorem recordedMessage_poolBooks {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    {input : TopLevel.Input} {run : TopLevel.Result}
    (noGas : input.message.context.block.rules.stateGas = none) (inputCode : InputCodeOK input)
    (coded : input.checkpoint.world.state.getCode manager = managerCode)
    (accepted : TopLevel.run input = .ok run)
    (recorded : ∀ root, run.execution? = some root → root ∈ block.body.executions)
    (noDeletionAtInput : manager ∉ input.checkpoint.selfDestructs)
    {G : Ghost} (initial : RelOn (managerHashed hist ++ listed) input.checkpoint.world G) :
    PoolBooksAtState (managerHashed hist ++ listed) (run.settlement input).state ∧
      manager ∉ (run.settlement input).accountsToDelete ∧
      ∀ root, run.execution? = some root → PoolBooksAtRoot (managerHashed hist ++ listed) root := by
  have contract : HoldsContractCode input.checkpoint.world manager := by
    change (input.checkpoint.world.state.getCode manager).size ≠ 0 ∧
      ¬ isValidDelegation (input.checkpoint.world.state.getCode manager)
    rw [coded]
    exact ⟨managerCode_size_ne, Owed.managerCode_not_designator⟩
  have rootCode (root) (entered : run.execution? = some root) : RootCodeAt root manager managerCode :=
    topLevel_root_code_noStateGas managerCode_size_ne Owed.managerCode_not_designator noGas inputCode coded accepted entered
  obtain ⟨codeAfter, noDeletion⟩ := topLevel_settlement_code_noDeletion managerCode_size_ne
    Owed.managerCode_not_designator noGas inputCode coded
    noDeletionAtInput accepted
    (fun root entered v seen recipient =>
      (code_in_root (rootCode root entered) seen (beq_iff_eq.mpr recipient)).2.1)
  rcases topLevel_settlement_storage contract noGas accepted with ⟨noRoot, words⟩ |
      ⟨root, entered, entry, prepared, settledState⟩
  · refine ⟨⟨codeAfter, G, relOn_of_storageUnchanged words initial⟩, noDeletion, ?_⟩
    intro root entered
    rw [noRoot] at entered
    cases entered
  · have code := rootCode root entered
    have protectedAccount : root.frame.checkpoint.world.state.Protected manager := by
      apply protected_of_code
      change (root.frame.checkpoint.world.state.getCode manager).size ≠ 0
      rw [code.checkpoint]
      exact managerCode_size_ne
    have entryKept := (enterWith_keeps_account manager root.frame root.frame.checkpoint
      protectedAccount code.depositOther).1 root.running entry
    have atCheckpoint := relOn_of_storageUnchanged prepared initial
    obtain ⟨G', settled, _⟩ := recordedRoot_poolBooks inHistory separated (recorded root entered) code entry atCheckpoint
    refine ⟨⟨codeAfter, G', relOn_of_storageUnchanged ?_ settled⟩, noDeletion, ?_⟩
    · change StorageUnchanged manager (settledWorld root).state (run.settlement input).state
      rw [settledState]
      exact StorageUnchanged.refl manager _
    · intro x seen
      rw [entered, Option.some.injEq] at seen
      subst x
      exact ⟨⟨G, relOn_sload entryKept.sload_eq atCheckpoint⟩, ⟨G', settled⟩⟩

/-- The related books carry through all operations of a recorded block. The body's actual
root membership decides which message interiors contribute to the retained call view. -/
theorem recordedBlock_poolBooks {hist : History} (forks : UnderManagerForks hist)
    {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    {block : Block.Run hist.cfg} (inHistory : block ∈ hist.runs)
    (initial : PoolBooksAtState (managerHashed hist ++ listed) block.parent.state) :
    PoolBooksAtState (managerHashed hist ++ listed) block.post.state ∧
      ∀ root ∈ block.body.executions, PoolBooksAtRoot (managerHashed hist ++ listed) root := by
  let S := managerHashed hist ++ listed
  let ctx := initBlockContext block.fork block.parent block.block.header
  have noGas : ctx.rules.stateGas = none := forks.noStateGas block inHistory
  refine carryBlockWithMembership (At := PoolBooksAtState S) (Seen := PoolBooksAtRoot S) block initial ?_
  intro before op record after accepted inBody books
  have recorded (root) (entered : record.execution? = some root) : root ∈ block.body.executions :=
    List.mem_filterMap.mpr ⟨record, inBody, entered⟩
  refine carryRecordedOperationWithRoots (block := ctx) (Relevant := fun root => root ∈ block.body.executions)
    (fun ⟨code, G, atState⟩ address amount => by
      obtain ⟨keptCode, keptBooks⟩ := poolBooks_addBalance code atState address amount
      exact ⟨keptCode, G, keptBooks⟩) ?_ ?_ accepted recorded books
  · intro s output tx index run nextOutput acceptedTx roots start
    obtain ⟨code, G, atState⟩ := start
    obtain ⟨admitted, prepared, acceptedPrep, entryEq, messageRan⟩ := transaction_run_input acceptedTx
    obtain ⟨inputCode, inputBlock, codeAtInput⟩ := transaction_prepare_code managerCode_size_ne code acceptedPrep
    obtain ⟨_, _, _, noDelete⟩ := transaction_prepare_start acceptedPrep
    have inputNoGas : run.entry.message.context.block.rules.stateGas = none := by rw [entryEq, inputBlock, noGas]
    have preparedWords := transaction_prepare_storageUnchanged (a := manager)
      (by rw [code]; exact managerCode_size_ne) acceptedPrep
    have atInput : RelOn S run.entry.checkpoint.world G := by
      rw [entryEq]
      exact relOn_of_storageUnchanged preparedWords atState
    obtain ⟨⟨codeAfter, G', settled⟩, noDeletion, seen⟩ := recordedMessage_poolBooks inHistory separated
      inputNoGas (entryEq.symm ▸ inputCode) (entryEq.symm ▸ codeAtInput) messageRan roots
      (by rw [entryEq]; exact noDelete manager) atInput
    have suffix := txSettledState_storageUnchanged managerCode_size_ne inputNoGas codeAfter noDeletion
    refine ⟨⟨?_, G', ?_⟩, seen⟩
    · rw [← txSettledState_of_run acceptedTx]
      exact txSettledState_keep_code managerCode_size_ne codeAfter noDeletion
    · rw [← txSettledState_of_run acceptedTx]
      exact relOn_of_storageUnchanged suffix settled
  · intro s address data run acceptedSys roots start
    obtain ⟨code, G, atState⟩ := start
    obtain ⟨stateEq, inputBlock, inputCode, noDelete, messageRan⟩ := systemRun_input acceptedSys
    obtain ⟨after, _, seen⟩ := recordedMessage_poolBooks inHistory separated
      (by rw [inputBlock, noGas]) inputCode (by rw [stateEq, code]) messageRan roots (noDelete manager)
      (relOn_of_storageUnchanged (by rw [StorageUnchanged, stateWorld, stateEq]) atState)
    exact ⟨after, seen⟩

/-- Over the actual chain after the fresh account proof, every later block end has related
pool books and each subsequent recorded root has books at entry and settlement. -/
theorem poolBooks_fromFresh {hist : History} (forks : UnderManagerForks hist) {listed : List Bytes}
    (separated : NoSlotCollision hist listed.toFinset) {k : Nat} (fresh : FreshAtBlockEnd hist k) :
    ∀ n (nIn : n < hist.runs.length), k ≤ n →
      PoolBooksAtState (managerHashed hist ++ listed) hist.runs[n].post.state ∧
        (k < n → ∀ root ∈ hist.runs[n].body.executions, PoolBooksAtRoot (managerHashed hist ++ listed) root) := by
  obtain ⟨kIn, code, books⟩ := poolBooks_atFreshEnd fresh separated
  exact (carryHistoryFromEnd hist.isHistory (fun block member => recordedBlock_poolBooks forks separated member)
    k kIn ⟨code, emptyGhost, books⟩).2

/-- The block-end ordering obligation of the approved statement follows from the native
pool-book invariant. -/
theorem liquidityOnlyInOrder_native : LiquidityOnlyInOrder :=
  liquidityOnlyInOrder_of_poolBooks (fun _ forks _ _ m mIn fresh time separated =>
    (poolBooks_fromFresh forks separated fresh m mIn time).1.2)

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PoolManager

/-- The fee walk reads an immediate call's reply from the node itself. The accounting walk
records the same call in its predecessor argument. -/
def feeSegmentPrev (n : Frame.Run.Node) (prev : Option Frame.Run.Node) : Option Frame.Run.Node :=
  if IsDoneCall n = true then none else prev

/-- The accounting and fee walks start at the same node. -/
theorem feeSegmentStart {F n : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (frame : ManagerFrame F) (start : SegStartDone F prev n) : SegStartAt F (feeSegmentPrev n prev) n := by
  rcases start with ⟨rfl, rfl⟩ | ⟨c, rfl, member, ran, resumes⟩ | ⟨rfl, member, done⟩
  · exact Or.inl ⟨by unfold feeSegmentPrev; split <;> rfl, rfl⟩
  · have notDone : IsDoneCall n ≠ true := by
      intro done
      have notCall := managerFrame_resume_not_call frame c member (isRanCall_isCallNode ran).1 n resumes
      rw [isDoneCall_isCall done] at notCall
      cases notCall
    exact Or.inr (Or.inl ⟨c, by rw [feeSegmentPrev, ite_eq_right notDone], member, ran, resumes⟩)
  · exact Or.inr (Or.inr ⟨by rw [feeSegmentPrev, ite_eq_left done], member, done⟩)

theorem finishedCall_hasResume {F : Frame.Run.Node} (finished : Frame.rawFinished F.exit = true)
    (call : IsCallNode F = true) :
    (∃ u, F.parentNext = some u) ∧ (IsRanCall F = true ∨ IsDoneCall F = true) := by
  rcases F with ⟨r, raw, run⟩
  cases run with
  | halt | next => cases call
  | callDone stepped entered resumed rest => exact ⟨⟨⟨_, _, rest⟩, rfl⟩, Or.inr rfl⟩
  | callRan stepped entered child resumed rest => exact ⟨⟨⟨_, _, rest⟩, rfl⟩, Or.inl rfl⟩
  | callDoneEnd stepped entered resumed | callRanEnd stepped entered _ resumed =>
    change Frame.rawFinished _ = true at finished
    rw [resumeCaller_error_raw resumed] at finished
    cases finished

/-- The selected update starts at a segment of the recorded frame, and the bytecode node
where the model reads its arguments exists in all three callback cases. -/
theorem retainedManager_updateStart {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sel : Nat) :
    ∃ prev n u, SegStartDone F prev n ∧ IsUpdateStart F sel (feeSegmentPrev n prev) n ∧
      updateNode F sel = some u := by
  cases before : beforeCall F sel with
  | none =>
    have stays := finished_stays_of_quiet finished (managerFrame_entry_not_call frame)
      (managerFrame_entry_not_finish frame)
    have resumes : ∃ u, F.parentNext = some u := by
      rcases F with ⟨r, raw, run⟩
      cases run with
      | next stepped rest | callDone stepped _ _ rest => exact ⟨⟨_, _, rest⟩, rfl⟩
      | halt | callDoneEnd | callRan | callRanEnd => cases stays
    obtain ⟨u, resumes⟩ := resumes
    refine ⟨none, F, u, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [IsUpdateStart, before]
      exact ⟨by unfold feeSegmentPrev; split <;> rfl, rfl⟩
    · rw [updateNode, before]
      exact resumes
  | some c =>
    have member := beforeCall_mem before
    obtain ⟨_, exitEq, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F c).mpr member
    obtain ⟨sp, spawn⟩ := beforeCall_spawn before
    have isCall : IsCallNode c = true := isCallNode_of_spawn (v := bare c) spawn
    obtain ⟨⟨u, resumes⟩, kind⟩ := finishedCall_hasResume (exitEq ▸ finished) isCall
    have update : updateNode F sel = some u := by rw [updateNode, before]; exact resumes
    rcases kind with ran | done
    · have notDone : IsDoneCall u ≠ true := by
        intro done
        have quiet := managerFrame_resume_not_call frame c member isCall u resumes
        rw [isDoneCall_isCall done] at quiet
        cases quiet
      refine ⟨some c, u, u, Or.inr (Or.inl ⟨c, rfl, member, ran, resumes⟩), ?_, update⟩
      simp only [IsUpdateStart, before, ran, ↓reduceIte, feeSegmentPrev, ite_eq_right notDone]
      exact ⟨trivial, resumes⟩
    · have notRan : IsRanCall c ≠ true := by
        intro ran
        rw [(isRanCall_isCallNode ran).2] at done
        cases done
      refine ⟨some c, c, u, Or.inr (Or.inr ⟨rfl, member, done⟩), ?_, update⟩
      simp only [IsUpdateStart, before, ite_eq_right notRan, feeSegmentPrev, ite_eq_left done]
      exact ⟨trivial, trivial⟩

/-- A retained top-level manager call has the context and result used by the fee walk. -/
theorem ManagerCallOnView.ofRoot {root : TopLevel.Execution}
    (entered : enterWith root.frame root.frame.checkpoint = .run root.running)
    (retained : Frame.settlementCommits root.frame root.outcome = true)
    (frame : ManagerFrame ⟨root.running, root.outcome, root.run⟩) :
    ManagerCallOnView ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩
      ⟨root.running, root.outcome, root.run⟩ := by
  obtain ⟨_, context, _⟩ := Frame.enterWith_run entered
  obtain ⟨_, _, _, _, _, _, success⟩ := Frame.settlementCommits_iff.mp retained
  refine ⟨frame, Frame.finished_of_settlementCommits retained, rfl, ?_, ?_, ?_, rfl⟩
  · change succeeded (root.outcome >>= settle root.frame) = true
    rw [success]
    rfl
  · exact (congrArg CallContext.calldata context).symm
  · exact (congrArg CallContext.recipient context).symm

/-- A retained running child has the manager call observation recorded by the caller. -/
theorem ManagerCallOnView.ofChild {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit}
    {parent : CallContext} {run : Frame.Run cr (.exit raw)} (entered : enter f = .run cr)
    (retained : Frame.settlementCommits f raw = true) (frame : ManagerFrame ⟨cr, raw, run⟩) :
    ManagerCallOnView ⟨some parent, f.message, true, cr.state.world, raw >>= settle f⟩ ⟨cr, raw, run⟩ := by
  have context := Frame.enter_run_context entered
  obtain ⟨_, _, _, _, _, _, success⟩ := Frame.settlementCommits_iff.mp retained
  refine ⟨frame, Frame.finished_of_settlementCommits retained, rfl, ?_, ?_, ?_, rfl⟩
  · change succeeded (raw >>= settle f) = true
    rw [success]
    rfl
  · exact (congrArg CallContext.calldata context).symm
  · exact (congrArg CallContext.recipient context).symm

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof

private theorem collect_cons_ok {head : Blanc.CL.Outcome (List Blanc.CL.StepCredit)}
    {rest : List (Blanc.CL.Outcome (List Blanc.CL.StepCredit))} {credits : List Blanc.CL.StepCredit}
    (ok : collect (head :: rest) = .ok credits) :
    ∃ own nested, head = .ok own ∧ collect rest = .ok nested ∧ credits = own ++ nested := by
  cases head with
  | revert | outOfFuel => cases ok
  | ok own =>
    cases restResult : collect rest with
    | revert | outOfFuel => rw [collect, restResult] at ok; cases ok
    | ok nested =>
      rw [collect, restResult] at ok
      change Blanc.CL.Outcome.ok (own ++ nested) = .ok credits at ok
      cases ok
      exact ⟨own, nested, rfl, rfl, rfl⟩

/-- The call view lists the containing call before the items it runs. Move that call's computed
credits ahead of the earlier callback credits while keeping the same wrapped total. -/
theorem FeeSpan.callBeforePrefix {key : PoolKey} {side : Side} {r : TickRange}
    {before middle after : World} {item : Item} {earlier later : List Item}
    (prefixSpan : FeeSpan key side r before middle earlier)
    (suffixSpan : FeeSpan key side r middle after (item :: later)) :
    FeeSpan key side r before after (item :: (earlier ++ later)) := by
  obtain ⟨firstCredits, firstOk, firstGrowth⟩ := prefixSpan
  obtain ⟨restCredits, restOk, restGrowth⟩ := suffixSpan
  rw [List.map_cons] at restOk
  obtain ⟨own, nested, ownOk, nestedOk, rfl⟩ := collect_cons_ok restOk
  refine ⟨own ++ (firstCredits ++ nested), ?_, ?_⟩
  · rw [List.map_cons, List.map_append, ownOk, collect, collect_append firstOk nestedOk]
    rfl
  · simp only [restGrowth, firstGrowth, List.filter_append, totalGrowth_append]
    rw [Blanc.Lift.WordBits.U256.add_assoc]
    congr 1
    rw [← Blanc.Lift.WordBits.U256.add_assoc,
      @U256.add_comm (totalGrowth (firstCredits.filter _)) (totalGrowth (own.filter _)),
      Blanc.Lift.WordBits.U256.add_assoc]

/-- Unchanged persistent storage keeps a range's fee-growth readback. -/
theorem feeGrowthInside_of_storageUnchanged {before after : World} {key : PoolKey} {side : Side} {r : TickRange}
    (storage : StorageUnchanged manager before.state after.state) :
    feeGrowthInside after key side r = feeGrowthInside before key side r := by
  let T := [poolPre key, tickPre key r.lo, tickPre key r.hi]
  have words : RangeWordsKept T before after := .of_sload (fun k => by unfold sload; rw [storage])
  have base : poolPre key ∈ T := List.mem_cons_self
  have lo : tickPre key r.lo ∈ T := List.mem_cons_of_mem _ List.mem_cons_self
  have hi : tickPre key r.hi ∈ T := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  exact congrArg Nat.toU256 (words.growth side.idx base lo hi)

/-- Use storage-preserving steps at either boundary of the fee span. -/
theorem FeeSpan.extendStorage {key : PoolKey} {side : Side} {r : TickRange}
    {entry before after exit : World} {items : List Item}
    (span : FeeSpan key side r before after items)
    (prior : StorageUnchanged manager entry.state before.state)
    (post : StorageUnchanged manager after.state exit.state) : FeeSpan key side r entry exit items := by
  obtain ⟨credits, collected, growth⟩ := span
  exact ⟨credits, collected, (feeGrowthInside_of_storageUnchanged post).trans
    (growth.trans (congrArg (· + _) (feeGrowthInside_of_storageUnchanged prior)))⟩

/-- A recorded root's fee span uses its checkpoint and settlement. A retained root uses the fee
proof of its interpreter frame; a failed root contributes an empty credit list. -/
theorem recordedRoot_feeSpan {root : TopLevel.Execution} {key : PoolKey} {side : Side} {r : TickRange}
    (entry : enterWith root.frame root.frame.checkpoint = .run root.running)
    (code : RootCodeAt root manager managerCode)
    (frameSpan : Frame.settlementCommits root.frame root.outcome = true →
      ∀ ex, root.outcome = .ok ex →
        FeeSpan key side r root.running.state.world ex.state.world
          (.call ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩
            (did root.run) (settledWorld root) :: everywhere (did root.run))) :
    FeeSpan key side r root.frame.checkpoint.world (settledWorld root) (everywhere [executionDid root]) := by
  cases kept : succeeded root.settled with
  | false =>
    have failed : Frame.settlementCommits root.frame root.outcome = false := by
      apply Bool.eq_false_iff.mpr
      intro commits
      obtain ⟨o, gas, meter, world, sub, trail, success⟩ := Frame.settlementCommits_iff.mp commits
      change succeeded (root.outcome >>= settle root.frame) = false at kept
      rw [success] at kept
      cases kept
    refine ⟨[], ?_, ?_⟩
    · simp only [executionDid, kept, Bool.false_eq_true, ↓reduceIte, everywhere, List.nil_append,
        List.map_cons, List.map_nil, itemCredits, and_false, false_and, collect]
      rfl
    · rw [settledWorld_of_not_commits failed]
      change _ = _ + (0 : U256)
      exact (U256.add_zero _).symm
  | true =>
    have commits : Frame.settlementCommits root.frame root.outcome = true := by
      rcases result : root.settled with err | resultValue
      · rw [result] at kept; cases kept
      · cases resultValue with
        | halt | revert => rw [result] at kept; cases kept
        | success bytes gas meter world sub trail =>
          exact Frame.settlementCommits_iff.mpr ⟨bytes, gas, meter, world, sub, trail, result⟩
    obtain ⟨bytes, gas, meter, world, sub, trail, success⟩ := Frame.settlementCommits_iff.mp commits
    obtain ⟨ex, rawExit, settlement⟩ := Except.bind_eq_ok success
    have codeSize : (root.frame.checkpoint.world.state.get manager).code.size ≠ 0 := by
      change (root.frame.checkpoint.world.state.getCode manager).size ≠ 0
      rw [code.checkpoint]
      exact managerCode_size_ne
    have entryKept := (enterWith_keeps_account manager root.frame root.frame.checkpoint
      (protected_of_code codeSize) code.depositOther).1 root.running entry
    have exitKept := (settle_world settlement).2 manager code.depositOther
    have settledState : settledWorld root = world := by unfold settledWorld TopLevel.Execution.settled; rw [success]
    simp only [executionDid, kept, ↓reduceIte, everywhere, List.append_nil]
    refine (frameSpan commits ex rawExit).extendStorage entryKept.storage ?_
    rw [settledState]
    exact exitKept.storage

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof

/-- A frame's own call item contributes at its pool update. The traversal accounts for its
children through their recorded items. -/
noncomputable def feeSegmentItems (key : PoolKey) (F : Frame.Run.Node) (prev : Option Frame.Run.Node)
    (n : Frame.Run.Node) (made : Call) (resumed : World) : List Item := by
  classical
  exact if IsUpdateSegment F (feeSegmentPrev n prev) n key then [.call made (did F.run) resumed] else []

/-- Every native manager segment has the fee span of its own update contribution, including the
empty span of segments that make no update to the range. -/
theorem retainedSegment_feeSpan {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node} {made : Call} {resumed : World}
    {key : PoolKey} {side : Side} {r : TickRange} {G G₀ : Ghost}
    (view : ManagerCallOnView made F) (facts : FrameEntryFacts F)
    (retained : ∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block))
    (start : SegStartDone F prev n) (finish : SegEndN n m)
    (books : RelOn (managerHashed hist ++ listed) (nodeWorldN n) G)
    (entryBooks : RelOn (managerHashed hist ++ listed) (nodeWorldN F) G₀)
    (idListed : key.idPre ∈ listed) (poolListed : poolPre key ∈ listed)
    (loListed : tickPre key r.lo ∈ listed) (hiListed : tickPre key r.hi ∈ listed)
    (atStart : 0 < (tickInfo (nodeWorldN n) key r.lo).liquidityGross ∧
      0 < (tickInfo (nodeWorldN n) key r.hi).liquidityGross)
    (atEnd : 0 < (tickInfo (nodeWorldN m) key r.lo).liquidityGross ∧
      0 < (tickInfo (nodeWorldN m) key r.hi).liquidityGross) :
    FeeSpan key side r (nodeWorldN n) (nodeWorldN m) (feeSegmentItems key F prev n made resumed) := by
  classical
  let S := managerHashed hist ++ listed
  have apart : PreApart (S ++ constantPres) := by
    apply separated.preApart
    intro pre member
    simpa only [S, List.mem_append, Finset.mem_toList, List.mem_toFinset] using member
  have track {a z : Frame.Run.Node} (member : a ∈ Frame.Run.spine F.run) :
      ∀ pre ∈ segPreN a z, pre ∈ S := by
    intro pre produced
    obtain ⟨w, within, hashed⟩ := List.mem_filterMap.mp produced
    have inFrame := Blanc.Lift.UniswapV4.PoolManager.mem_spine_trans member (List.mem_of_mem_take within)
    exact List.mem_append_left _ (spine_hashes_mem_managerHashed inHistory retained view.frame.runsAs w inFrame pre hashed)
  have includeListed {pre : Bytes} (member : pre ∈ listed) : pre ∈ S := List.mem_append_right _ member
  by_cases update : IsUpdateSegment F (feeSegmentPrev n prev) n key
  · rw [feeSegmentItems, ite_eq_left update]
    obtain ⟨pool, ⟨selector, startUpdate⟩ | ⟨selector, startUpdate⟩⟩ := update
    · obtain ⟨_, _, u, _, _, updateNode⟩ := retainedManager_updateStart view.frame view.finished selBeforeSwap
      obtain ⟨credits, collected, growth⟩ := swapSegment_itemCredits view facts.recipient facts.sized
        selector pool startUpdate finish updateNode apart (track (Blanc.Lift.spine_self_mem F))
        (includeListed idListed) (includeListed poolListed) (includeListed loListed) (includeListed hiListed)
        books entryBooks atStart.1 atStart.2
      refine ⟨credits, ?_, growth⟩
      rw [List.map_singleton, collected, collect]
      simp only [collect, Blanc.CL.Outcome.map, List.append_nil]
    · obtain ⟨_, _, u, _, _, updateNode⟩ := retainedManager_updateStart view.frame view.finished selBeforeDonate
      obtain ⟨credit, collected, growth⟩ := donateSegment_itemCredits view facts.recipient facts.sized
        selector pool startUpdate finish updateNode apart (track (Blanc.Lift.spine_self_mem F))
        (includeListed loListed) (includeListed hiListed)
      refine ⟨[credit], ?_, growth⟩
      rw [List.map_singleton, collected, collect]
      rfl
  · rw [feeSegmentItems, ite_eq_right update]
    have keep := feeGrowth_nonUpdate (side := side) view.frame view.finished (allStaticProtectedKept F) facts.sized
      (feeSegmentStart view.frame start) finish
      (priorFrameHashes_of_retained inHistory retained view.frame.runsAs listed) (facts.spineHasCode_core start.mem)
      apart (track start.mem) books update (includeListed idListed) (includeListed poolListed)
      (includeListed loListed) (includeListed hiListed) atStart atEnd
    refine ⟨[], rfl, ?_⟩
    change _ = _ + (0 : U256)
    rw [U256.add_zero]
    exact keep

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager

private theorem segmentPredecessor_unique {F n : Frame.Run.Node} {a b : Option Frame.Run.Node}
    (frame : ManagerFrame F) (left : SegStartDone F a n) (right : SegStartDone F b n) : a = b := by
  have predecessor {c d : Frame.Run.Node} (hc : c ∈ Frame.Run.spine F.run)
      (hd : d ∈ Frame.Run.spine F.run) (cn : c.parentNext = some n) (dn : d.parentNext = some n) : c = d := by
    have fromLater {x y : Frame.Run.Node} (next : x.parentNext = some n) (next' : y.parentNext = some n)
        (member : y ∈ Frame.Run.spine x.run) : y = x := by
      rw [spine_of_parentNext_some next, List.mem_cons] at member
      exact member.resolve_right (not_mem_next next')
    rcases spine_mem_ordered hc hd with h | h
    · exact (fromLater cn dn h).symm
    · exact fromLater dn cn h
  have entryNotDone : IsDoneCall F ≠ true := by
    intro done
    have quiet := managerFrame_entry_not_call frame
    rw [isDoneCall_isCall done] at quiet
    cases quiet
  have resumedNotDone {c : Frame.Run.Node} (member : c ∈ Frame.Run.spine F.run)
      (ran : IsRanCall c = true) (resumes : c.parentNext = some n) (done : IsDoneCall n = true) : False := by
    have quiet := managerFrame_resume_not_call frame c member (isRanCall_isCallNode ran).1 n resumes
    rw [isDoneCall_isCall done] at quiet
    cases quiet
  rcases left with ⟨rfl, rfl⟩ | ⟨c, rfl, hc, rc, cn⟩ | ⟨rfl, _, dc⟩
  · rcases right with ⟨rfl, _⟩ | ⟨d, _, hd, _, dn⟩ | ⟨_, _, dd⟩
    · rfl
    · exact (not_mem_next dn hd).elim
    · exact (entryNotDone dd).elim
  · rcases right with ⟨rfl, rfl⟩ | ⟨d, rfl, hd, _, dn⟩ | ⟨_, _, dd⟩
    · exact (not_mem_next cn hc).elim
    · exact congrArg some (predecessor hc hd cn dn)
    · exact (resumedNotDone hc rc cn dd).elim
  · rcases right with ⟨rfl, rfl⟩ | ⟨d, _, hd, rd, dn⟩ | ⟨rfl, _, _⟩
    · exact (entryNotDone dc).elim
    · exact (resumedNotDone hd rd dn dc).elim
    · rfl

private theorem updateStart_unique {F n m : Frame.Run.Node} {prev prev' : Option Frame.Run.Node} {sel : Nat}
    (left : IsUpdateStart F sel prev n) (right : IsUpdateStart F sel prev' m) : n = m := by
  cases before : beforeCall F sel with
  | none =>
    rw [IsUpdateStart, before] at left right
    exact left.2.trans right.2.symm
  | some c =>
    cases ran : IsRanCall c with
    | false =>
      simp only [IsUpdateStart, before, ran, Bool.false_eq_true, ↓reduceIte] at left right
      exact left.2.trans right.2.symm
    | true =>
      simp only [IsUpdateStart, before, ran, ↓reduceIte] at left right
      exact Option.some.inj (left.2.symm.trans right.2)

/-- At most one segment start of a retained frame contributes the frame's own call item to the
tracked pool. The selected start exists for the swap and donation selectors. -/
theorem retainedManager_feeUpdate {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (key : PoolKey) :
    ∃ selected : Option Frame.Run.Node,
      (∀ n, selected = some n → ∃ prev, SegStartDone F prev n) ∧
      ∀ prev n, SegStartDone F prev n →
        (IsUpdateSegment F (feeSegmentPrev n prev) n key ↔ selected = some n) := by
  by_cases same : (frameKey F).id = key.id ∧
      (calldataSelector F.start.context.calldata = selSwap ∨ calldataSelector F.start.context.calldata = selDonate)
  · obtain ⟨pool, swap | donate⟩ := same
    · obtain ⟨chosenPrev, chosen, _, start, update, _⟩ := retainedManager_updateStart frame finished selBeforeSwap
      refine ⟨some chosen, fun n h => ⟨chosenPrev, Option.some.inj h ▸ start⟩, ?_⟩
      intro prev n startN
      constructor
      · rintro ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩
        · exact congrArg some (updateStart_unique update h)
        · exact ((show selSwap ≠ selDonate by decide +kernel) (swap.symm.trans h)).elim
      · intro eq
        have same := Option.some.inj eq
        subst n
        have eqPrev := segmentPredecessor_unique frame startN start
        subst prev
        exact ⟨pool, Or.inl ⟨swap, update⟩⟩
    · obtain ⟨chosenPrev, chosen, _, start, update, _⟩ := retainedManager_updateStart frame finished selBeforeDonate
      refine ⟨some chosen, fun n h => ⟨chosenPrev, Option.some.inj h ▸ start⟩, ?_⟩
      intro prev n startN
      constructor
      · rintro ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
        · exact ((show selSwap ≠ selDonate by decide +kernel) (h.symm.trans donate)).elim
        · exact congrArg some (updateStart_unique update h)
      · intro eq
        have same := Option.some.inj eq
        subst n
        have eqPrev := segmentPredecessor_unique frame startN start
        subst prev
        exact ⟨pool, Or.inr ⟨donate, update⟩⟩
  · refine ⟨none, ?_, ?_⟩
    · intro _ h
      cases h
    · intro prev n start
      constructor
      · rintro ⟨pool, ⟨swap, _⟩ | ⟨donate, _⟩⟩
        · exact (same ⟨pool, Or.inl swap⟩).elim
        · exact (same ⟨pool, Or.inr donate⟩).elim
      · intro h
        cases h

theorem finishNode_shape {n : Frame.Run.Node} (finish : IsFinishNode n = true) :
    n.parentNext = none ∧ IsCallNode n = false := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | halt => exact ⟨rfl, rfl⟩
  | next | callDone | callRan | callDoneEnd | callRanEnd => cases finish

private theorem retainedSegment_lastStart {S : List Bytes} {F n m x : Frame.Run.Node} {prev prevX : Option Frame.Run.Node}
    (segment : RelatedSegment S F prev n m) (finishes : IsFinishNode m = true)
    (startX : SegStartDone F prevX x) (reaches : x ∈ Frame.Run.spine n.run) : x = n := by
  by_contra ne
  have nMem := segment.start.mem
  have terminal := finishNode_shape finishes
  have beforeEnd {y : Frame.Run.Node} (member : y ∈ Frame.Run.spine n.run) : m ∈ Frame.Run.spine y.run := by
    rcases spine_mem_ordered member segment.finish.1 with h | h
    · exact h
    · rw [spine_of_parentNext_none terminal.1, List.mem_singleton] at h
      subst y
      exact spine_self_mem m
  rcases startX with ⟨_, rfl⟩ | ⟨c, _, cMem, ran, resumes⟩ | ⟨_, _, done⟩
  · exact ne (spine_mem_antisymm reaches nMem)
  · have cAfter : c ∈ Frame.Run.spine n.run := by
      rcases spine_mem_ordered nMem cMem with h | h
      · exact h
      · rw [spine_of_parentNext_some resumes, List.mem_cons] at h
        rcases h with rfl | h
        · exact spine_self_mem n
        · exact (ne (spine_mem_antisymm reaches h)).elim
    have cNe : c ≠ m := by
      intro h
      subst c
      rw [terminal.1] at resumes
      cases resumes
    rcases segment.finish.2.2.2 c cAfter (beforeEnd cAfter) cNe with quiet | ⟨_, done⟩
    · rw [(isRanCall_isCallNode ran).1, Bool.true_or] at quiet
      cases quiet
    · rw [(isRanCall_isCallNode ran).2] at done
      cases done
  · have xNe : x ≠ m := by
      intro h
      subst x
      rw [isDoneCall_isCall done] at terminal
      cases terminal.2
    rcases segment.finish.2.2.2 x reaches (beforeEnd reaches) xNe with quiet | ⟨h, _⟩
    · rw [isDoneCall_isCall done, Bool.true_or] at quiet
      cases quiet
    · exact ne h

/-- At a nonterminal segment, every segment start still ahead is either the current one or
in the next segment's suffix. The current start cannot recur in that suffix. -/
private theorem segmentAdvance_reaches {S : List Bytes} {F n m u x : Frame.Run.Node} {prev prevX : Option Frame.Run.Node}
    (segment : RelatedSegment S F prev n m) (nextStart : SegStartDone F (some m) u)
    (advance : (u = m ∧ IsDoneCall m = true) ∨ (m.parentNext = some u ∧ IsRanCall m = true))
    (startX : SegStartDone F prevX x) :
    (x ∈ Frame.Run.spine n.run ↔ x = n ∨ x ∈ Frame.Run.spine u.run) ∧ n ∉ Frame.Run.spine u.run := by
  have reachesU : u ∈ Frame.Run.spine n.run := by
    rcases advance with ⟨rfl, _⟩ | ⟨next, _⟩
    · exact segment.finish.1
    · refine mem_spine_trans segment.finish.1 ?_
      rw [spine_of_parentNext_some next]
      exact List.mem_cons_of_mem _ (spine_self_mem u)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro inside
    rcases spine_mem_ordered startX.mem nextStart.mem with before | after
    · rcases retainedSegment_priorStart segment.start segment.finish advance startX before with earlier | rfl
      · exact Or.inl (spine_mem_antisymm inside earlier)
      · exact Or.inr (spine_self_mem x)
    · exact Or.inr after
  · rintro (rfl | h)
    · exact spine_self_mem x
    · exact mem_spine_trans reachesU h
  · intro earlier
    rcases advance with ⟨rfl, done⟩ | ⟨next, _⟩
    · have same := spine_mem_antisymm reachesU earlier
      rw [segment.finish.2.2.1 same] at done
      cases done
    · exact not_mem_next next (mem_spine_trans earlier segment.finish.1)

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof Blanc.Lift

private theorem collect_append_eq (left right : List (Blanc.CL.Outcome (List Blanc.CL.StepCredit))) :
    collect (left ++ right) = match collect left with
      | .ok cs => (collect right).map (cs ++ ·)
      | .revert => .revert
      | .outOfFuel => .outOfFuel := by
  induction left with
  | nil =>
    cases h : collect right <;> simp only [List.nil_append, collect, h, Blanc.CL.Outcome.map]
  | cons head left ih =>
    cases head with
    | revert | outOfFuel => rw [List.cons_append, collect, collect]
    | ok cs =>
      rw [List.cons_append, collect, collect, ih]
      cases hleft : collect left <;> cases hright : collect right <;>
        simp only [Blanc.CL.Outcome.map, List.append_assoc]

/-- The ordinary instructions and calls with no credits can be inserted into a fee span
without changing the exact list of credits. -/
theorem FeeSpan.insertNoCredits {key : PoolKey} {side : Side} {r : TickRange}
    {before after : World} {left inserted right : List Item}
    (span : FeeSpan key side r before after (left ++ right))
    (empty : collect (inserted.map (itemCredits key side)) = .ok []) :
    FeeSpan key side r before after (left ++ inserted ++ right) := by
  obtain ⟨credits, collected, growth⟩ := span
  refine ⟨credits, ?_, growth⟩
  rw [List.append_assoc, List.map_append, List.map_append, collect_append_eq]
  rw [List.map_append, collect_append_eq] at collected
  have ignored : collect (inserted.map (itemCredits key side) ++ right.map (itemCredits key side)) =
      collect (right.map (itemCredits key side)) := by
    rw [collect_append_eq, empty]
    cases collect (right.map (itemCredits key side)) <;> simp only [Blanc.CL.Outcome.map, List.nil_append]
  rw [ignored]
  exact collected

private theorem nodeItems_noRan_credits (key : PoolKey) (side : Side) {w : Frame.Run.Node}
    (noChild : IsRanCall w = false) : collect ((nodeItems w).map (itemCredits key side)) = .ok [] := by
  rcases w with ⟨r, out, run⟩
  cases run with
  | callRan => cases noChild
  | halt | next | callDone | callDoneEnd | callRanEnd =>
    simp only [nodeItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero, everywhere,
      List.nil_append, List.map_cons, List.map_nil, itemCredits, Bool.false_eq_true, false_and, and_false,
      ↓reduceIte, collect, Blanc.CL.Outcome.map, List.nil_append]

private theorem collect_flatMap_empty (key : PoolKey) (side : Side) (nodes : List Frame.Run.Node)
    (noChild : ∀ w ∈ nodes, IsRanCall w = false) :
    collect ((nodes.flatMap nodeItems).map (itemCredits key side)) = .ok [] := by
  induction nodes with
  | nil => rfl
  | cons w rest ih =>
    rw [List.flatMap_cons, List.map_append]
    exact collect_append (nodeItems_noRan_credits key side (noChild w List.mem_cons_self))
      (ih (fun w hm => noChild w (List.mem_cons_of_mem _ hm)))

/-- A segment's prefix, up to its call or finishing boundary, contains no running child;
an immediate call at the start contributes no credits. -/
theorem feeSegment_prefix {n m : Frame.Run.Node} (finish : SegEndN n m) (key : PoolKey) (side : Side) :
    ∃ items, everywhere (did n.run) = items ++ everywhere (did m.run) ∧
      collect (items.map (itemCredits key side)) = .ok [] := by
  obtain ⟨k, atEnd⟩ := List.mem_iff_getElem?.mp finish.1
  let prefixNodes := (Frame.Run.spine n.run).take k
  refine ⟨prefixNodes.flatMap nodeItems, ?_, collect_flatMap_empty key side prefixNodes ?_⟩
  · rw [everywhere_did_eq_spine n.run, everywhere_did_eq_spine m.run, spine_drop n.run k m atEnd, ← List.flatMap_append]
    unfold prefixNodes
    rw [List.take_append_drop]
  · intro w member
    obtain ⟨j, bound, wAt⟩ := List.getElem_of_mem member
    have before : j < k := by
      have len : prefixNodes.length ≤ k := List.length_take_le _ _
      omega
    have atW : (Frame.Run.spine n.run)[j]? = some w := by
      have taken : prefixNodes[j]? = some w := List.getElem?_eq_some_iff.mpr ⟨bound, wAt⟩
      unfold prefixNodes at taken
      rwa [List.getElem?_take_of_lt before] at taken
    have ne : w ≠ m := by
      intro eq
      rw [eq] at atW
      exact (Nat.ne_of_lt before) (spine_index_unique n.run atW atEnd)
    rcases finish.2.2.2 w (List.mem_of_getElem? atW)
        (spine_mem_drop n.run atW atEnd (Nat.le_of_lt before)) ne with quiet | ⟨_, done⟩
    · apply Bool.eq_false_iff.mpr
      intro ran
      rw [(isRanCall_isCallNode ran).1, Bool.true_or] at quiet
      cases quiet
    · apply Bool.eq_false_iff.mpr
      intro ran
      rw [(isRanCall_isCallNode ran).2] at done
      cases done

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof Blanc.Lift

private noncomputable def pendingFeeItem (selected : Option Frame.Run.Node) (n : Frame.Run.Node)
    (own : Item) : List Item := by
  classical
  exact if ∃ x, selected = some x ∧ x ∈ Frame.Run.spine n.run then [own] else []

private theorem RelatedSegments.start {S : List Bytes} {F n last : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (segments : RelatedSegments S F prev n last) : SegStartDone F prev n := by
  cases segments with
  | finish segment _ | next segment _ _ => exact segment.start

private theorem pendingFeeItem_finish {S : List Bytes} {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (selected : Option Frame.Run.Node) (key : PoolKey) (made : Call) (resumed : World)
    (segment : RelatedSegment S F prev n m) (finishes : IsFinishNode m = true)
    (isStart : ∀ x, selected = some x → ∃ p, SegStartDone F p x)
    (exactUpdate : ∀ p x, SegStartDone F p x →
      (IsUpdateSegment F (feeSegmentPrev x p) x key ↔ selected = some x)) :
    pendingFeeItem selected n (.call made (did F.run) resumed) = feeSegmentItems key F prev n made resumed := by
  classical
  unfold pendingFeeItem feeSegmentItems
  have present : (∃ x, selected = some x ∧ x ∈ Frame.Run.spine n.run) ↔
      IsUpdateSegment F (feeSegmentPrev n prev) n key := by
    rw [exactUpdate prev n segment.start]
    constructor
    · rintro ⟨x, eq, reaches⟩
      obtain ⟨p, start⟩ := isStart x eq
      rw [retainedSegment_lastStart segment finishes start reaches] at eq
      exact eq
    · intro eq
      exact ⟨n, eq, spine_self_mem n⟩
  by_cases here : IsUpdateSegment F (feeSegmentPrev n prev) n key
  · rw [ite_eq_left here, ite_eq_left (present.mpr here)]
  · rw [ite_eq_right here, ite_eq_right (fun h => here (present.mp h))]

private theorem pendingFeeItem_advance {S : List Bytes} {F n m u : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (selected : Option Frame.Run.Node) (key : PoolKey) (made : Call) (resumed : World)
    (segment : RelatedSegment S F prev n m) (nextStart : SegStartDone F (some m) u)
    (advance : (u = m ∧ IsDoneCall m = true) ∨ (m.parentNext = some u ∧ IsRanCall m = true))
    (isStart : ∀ x, selected = some x → ∃ p, SegStartDone F p x)
    (exactUpdate : ∀ p x, SegStartDone F p x →
      (IsUpdateSegment F (feeSegmentPrev x p) x key ↔ selected = some x)) :
    pendingFeeItem selected n (.call made (did F.run) resumed) =
      feeSegmentItems key F prev n made resumed ++ pendingFeeItem selected u (.call made (did F.run) resumed) := by
  classical
  cases selected with
  | none =>
    have noUpdate : ¬ IsUpdateSegment F (feeSegmentPrev n prev) n key := by
      rw [exactUpdate prev n segment.start]
      intro eq
      cases eq
    simp only [pendingFeeItem, feeSegmentItems, ite_eq_right noUpdate, reduceCtorEq, false_and, exists_false,
      ↓reduceIte, List.nil_append]
  | some x =>
    obtain ⟨p, start⟩ := isStart x rfl
    have ⟨included, earlier⟩ := segmentAdvance_reaches segment nextStart advance start
    have update : IsUpdateSegment F (feeSegmentPrev n prev) n key ↔ x = n := by
      rw [exactUpdate prev n segment.start, Option.some.injEq]
    have isPresent {w : Frame.Run.Node} : (∃ y, some x = some y ∧ y ∈ Frame.Run.spine w.run) ↔
        x ∈ Frame.Run.spine w.run := by
      constructor
      · rintro ⟨y, eq, reaches⟩
        rw [Option.some.inj eq]
        exact reaches
      · intro reaches
        exact ⟨x, rfl, reaches⟩
    simp only [pendingFeeItem, feeSegmentItems, isPresent, update]
    by_cases here : x = n
    · subst x
      rw [ite_eq_left rfl, ite_eq_left (spine_self_mem n), ite_eq_right earlier, List.append_nil]
    · rw [ite_eq_right here, List.nil_append]
      by_cases later : x ∈ Frame.Run.spine u.run
      · rw [ite_eq_left later, ite_eq_left (included.mpr (Or.inr later))]
      · rw [ite_eq_right later, ite_eq_right (fun h => (included.mp h).elim here later)]

private theorem FeeSpan.pendingCallBefore {key : PoolKey} {side : Side} {r : TickRange}
    {before middle after : World} {selected : Option Frame.Run.Node} {u : Frame.Run.Node}
    {own : Item} {earlier later : List Item}
    (first : FeeSpan key side r before middle earlier)
    (second : FeeSpan key side r middle after (pendingFeeItem selected u own ++ later)) :
    FeeSpan key side r before after (pendingFeeItem selected u own ++ (earlier ++ later)) := by
  classical
  unfold pendingFeeItem at second ⊢
  split at second <;> rename_i selectedIn
  · rw [ite_eq_left selectedIn, List.singleton_append]
    rw [List.singleton_append] at second
    exact first.callBeforePrefix second
  · rw [ite_eq_right selectedIn, List.nil_append]
    rw [List.nil_append] at second
    exact first.append second

/-- Compose the fee contributions of the manager's actual segments with the fee spans of
children at the same caller resumptions. List order is the approved call view's order. -/
theorem retainedManager_segments_feeSpan {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    {F last : Frame.Run.Node} {made : Call} {resumed : World}
    {key : PoolKey} {side : Side} {r : TickRange} {G₀ : Ghost}
    (view : ManagerCallOnView made F) (facts : FrameEntryFacts F)
    (retained : ∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block))
    (segments : RelatedSegments (managerHashed hist ++ listed) F none F last)
    (entryBooks : RelOn (managerHashed hist ++ listed) (nodeWorldN F) G₀)
    (idListed : key.idPre ∈ listed) (poolListed : poolPre key ∈ listed)
    (loListed : tickPre key r.lo ∈ listed) (hiListed : tickPre key r.hi ∈ listed)
    (live : ∀ w ∈ Frame.Run.spine F.run, 0 < (tickInfo (nodeWorldN w) key r.lo).liquidityGross ∧
      0 < (tickInfo (nodeWorldN w) key r.hi).liquidityGross)
    (resumeSpan : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
      ∀ G, RelOn (managerHashed hist ++ listed) (nodeWorldN m) G →
        FeeSpan key side r (nodeWorldN m) (nodeWorldN u) (nodeItems m)) :
    FeeSpan key side r (nodeWorldN F) (nodeWorldN last)
      (.call made (did F.run) resumed :: everywhere (did F.run)) := by
  classical
  let own := Item.call made (did F.run) resumed
  obtain ⟨selected, isStart, exactUpdate⟩ := retainedManager_feeUpdate view.frame view.finished key
  have localSpan {prev n m} (segment : RelatedSegment (managerHashed hist ++ listed) F prev n m) :
      FeeSpan key side r (nodeWorldN n) (nodeWorldN m) (feeSegmentItems key F prev n made resumed) := by
    obtain ⟨G, books⟩ := segment.atStart
    exact retainedSegment_feeSpan inHistory separated view facts retained segment.start segment.finish books entryBooks
      idListed poolListed loListed hiListed (live n segment.start.mem)
      (live m (Blanc.Lift.UniswapV4.PoolManager.mem_spine_trans segment.start.mem segment.finish.1))
  have foldSegments {prev n last} (walk : RelatedSegments (managerHashed hist ++ listed) F prev n last) :
      FeeSpan key side r (nodeWorldN n) (nodeWorldN last)
        (pendingFeeItem selected n own ++ everywhere (did n.run)) := by
    induction walk with
    | @finish prev n m segment finishes =>
      obtain ⟨quiet, splitView, quietCredits⟩ := feeSegment_prefix segment.finish key side
      have terminal := finishNode_shape finishes
      have noRan : IsRanCall m = false := by
        apply Bool.eq_false_iff.mpr
        intro ran
        rw [(isRanCall_isCallNode ran).1] at terminal
        cases terminal.2
      have empty : collect ((everywhere (did n.run)).map (itemCredits key side)) = .ok [] := by
        rw [splitView, everywhere_did_eq_spine m.run, spine_of_parentNext_none terminal.1,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]
        exact collect_append quietCredits (nodeItems_noRan_credits key side noRan)
      rw [pendingFeeItem_finish selected key made resumed segment finishes isStart exactUpdate]
      have span := localSpan segment
      rw [← List.append_nil (feeSegmentItems key F prev n made resumed)] at span
      simpa only [List.append_nil] using span.insertNoCredits empty
    | @next prev n m u last segment advance remaining ih =>
      obtain ⟨quiet, splitView, quietCredits⟩ := feeSegment_prefix segment.finish key side
      rw [pendingFeeItem_advance selected key made resumed segment remaining.start advance isStart exactUpdate, splitView]
      have afterLocal : FeeSpan key side r (nodeWorldN m) (nodeWorldN last)
          (pendingFeeItem selected u own ++ everywhere (did m.run)) := by
        rcases advance with ⟨rfl, _⟩ | ⟨resumes, ran⟩
        · exact ih
        · obtain ⟨G, books⟩ := segment.atEnd
          have member := Blanc.Lift.UniswapV4.PoolManager.mem_spine_trans segment.start.mem segment.finish.1
          have child := resumeSpan m member u resumes ran G books
          have split : everywhere (did m.run) = nodeItems m ++ everywhere (did u.run) := by
            rw [everywhere_did_eq_spine m.run, spine_of_parentNext_some resumes, List.flatMap_cons,
              ← everywhere_did_eq_spine u.run]
          rw [split]
          exact child.pendingCallBefore ih
      have combined := (localSpan segment).append afterLocal
      rw [← List.append_assoc] at combined
      simpa only [List.append_assoc] using combined.insertNoCredits quietCredits
  have folded := foldSegments segments
  cases select : selected with
  | some x =>
    obtain ⟨prev, start⟩ := isStart x select
    have included : ∃ w, selected = some w ∧ w ∈ Frame.Run.spine F.run := ⟨x, select, start.mem⟩
    simpa only [pendingFeeItem, ite_eq_left included, List.singleton_append, own] using folded
  | none =>
    have missing : ¬ ∃ x, selected = some x ∧ x ∈ Frame.Run.spine F.run := by
      rintro ⟨x, found, _⟩
      rw [select] at found
      cases found
    have noOwn : itemCredits key side own = .ok [] := by
      by_cases pool : (frameKey F).id = key.id
      · have noSelector {sel beforeSel : Nat}
            (kind : sel = selSwap ∧ beforeSel = selBeforeSwap ∨ sel = selDonate ∧ beforeSel = selBeforeDonate) :
            calldataSelector F.start.context.calldata ≠ sel := by
          intro selector
          obtain ⟨p, n, _, start, update, _⟩ := retainedManager_updateStart view.frame view.finished beforeSel
          have produces : IsUpdateSegment F (feeSegmentPrev n p) n key := by
            rcases kind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨pool, Or.inl ⟨selector, update⟩⟩
            · exact ⟨pool, Or.inr ⟨selector, update⟩⟩
          have found := (exactUpdate p n start).mp produces
          rw [select] at found
          cases found
        have noSwap := noSelector (sel := selSwap) (beforeSel := selBeforeSwap) (Or.inl ⟨rfl, rfl⟩)
        have noDonate := noSelector (sel := selDonate) (beforeSel := selBeforeDonate) (Or.inr ⟨rfl, rfl⟩)
        unfold own itemCredits callCredits
        dsimp only
        rw [view.calldata, ite_eq_right noSwap, ite_eq_right noDonate]
        split <;> rfl
      · have noPool : (calldataKey made.message.context.calldata 0).id ≠ key.id := by
          rw [view.calldata]
          exact pool
        unfold own itemCredits
        dsimp only
        split
        · rename_i applicable
          exact (noPool applicable.2.2.2).elim
        · rfl
    have quiet : collect ([own].map (itemCredits key side)) = .ok [] := by
      rw [List.map_singleton, noOwn, collect]
      rfl
    rw [pendingFeeItem, ite_eq_right missing] at folded
    have full := folded.insertNoCredits (inserted := [own]) quiet
    simpa only [List.nil_append, List.singleton_append, own] using full

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof Blanc.Lift

private theorem feeGrowthInside_of_words {before after : World} {key : PoolKey} {side : Side} {r : TickRange}
    (words : ∀ k, sload manager after k = sload manager before k) :
    feeGrowthInside after key side r = feeGrowthInside before key side r := by
  let T := [poolPre key, tickPre key r.lo, tickPre key r.hi]
  have kept : RangeWordsKept T before after := .of_sload words
  exact congrArg Nat.toU256 (kept.growth side.idx List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))))

private theorem FeeSpan.noChange {key : PoolKey} {side : Side} {r : TickRange} {before after : World}
    {items : List Item} (empty : collect (items.map (itemCredits key side)) = .ok [])
    (words : ∀ k, sload manager after k = sload manager before k) : FeeSpan key side r before after items := by
  refine ⟨[], empty, ?_⟩
  change _ = _ + (0 : U256)
  rw [U256.add_zero]
  exact feeGrowthInside_of_words words

private theorem FeeSpan.extendWords {key : PoolKey} {side : Side} {r : TickRange}
    {entry before after exit : World} {items : List Item}
    (span : FeeSpan key side r before after items)
    (prior : ∀ k, sload manager before k = sload manager entry k)
    (post : ∀ k, sload manager exit k = sload manager after k) : FeeSpan key side r entry exit items := by
  obtain ⟨credits, collected, growth⟩ := span
  exact ⟨credits, collected, (feeGrowthInside_of_words post).trans
    (growth.trans (congrArg (· + _) (feeGrowthInside_of_words prior)))⟩

private theorem wholeFrameView_next {w u : Frame.Run.Node} (next : w.parentNext = some u) :
    everywhere (did w.run) = nodeItems w ++ everywhere (did u.run) := by
  rw [everywhere_did_eq_spine w.run, spine_of_parentNext_some next, List.flatMap_cons,
    ← everywhere_did_eq_spine u.run]

private theorem wholeFrameView_last {w : Frame.Run.Node} (last : w.parentNext = none) :
    everywhere (did w.run) = nodeItems w := by
  rw [everywhere_did_eq_spine w.run, spine_of_parentNext_none last,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem feeSpan_nonManager {F : Frame.Run.Node} {key : PoolKey} {side : Side} {r : TickRange}
    (facts : FrameEntryFacts F) (other : F.start.context.recipient ≠ manager)
    (finished : Frame.rawFinished F.exit = true) {e : Frame.Exit} (exited : F.exit = .ok e)
    (childSpan : ∀ w ∈ Frame.Run.spine F.run, ∀ u, w.parentNext = some u → IsRanCall w = true →
      FeeSpan key side r (nodeWorldN w) (nodeWorldN u) (nodeItems w)) :
    FeeSpan key side r F.start.state.world e.state.world (everywhere (did F.run)) := by
  have walk : ∀ len (w : Frame.Run.Node), (Frame.Run.spine w.run).length = len → w ∈ Frame.Run.spine F.run →
      FeeSpan key side r (nodeWorldN w) e.state.world (everywhere (did w.run)) := by
    intro len
    induction len using Nat.strong_induction_on with
    | ind len ih =>
      intro w length member
      cases next : w.parentNext with
      | none =>
        obtain ⟨_, sameExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F w).mpr member
        obtain ⟨last, atEnd, atFinish⟩ := spine_last_finish w.run (sameExit ▸ finished)
        rw [spine_of_parentNext_none next, List.getLast?_singleton, Option.some.injEq] at atEnd
        subst last
        have noRan : IsRanCall w = false := by
          apply Bool.eq_false_iff.mpr
          intro ran
          have notCall := (finishNode_shape atFinish).2
          rw [(isRanCall_isCallNode ran).1] at notCall
          cases notCall
        rw [wholeFrameView_last next]
        exact FeeSpan.noChange (nodeItems_noRan_credits key side noRan)
          (finishNode_managerKept facts member atFinish exited).sload_eq
      | some u =>
        have uMem := Blanc.Lift.UniswapV4.PoolManager.mem_spine_trans member (by
          rw [spine_of_parentNext_some next]
          exact List.mem_cons_of_mem _ (spine_self_mem u))
        have shorter : (Frame.Run.spine u.run).length < len := by
          rw [spine_of_parentNext_some next, List.length_cons] at length
          omega
        have after := ih _ shorter u rfl uMem
        have stepSpan : FeeSpan key side r (nodeWorldN w) (nodeWorldN u) (nodeItems w) := by
          have protectedManager := protected_of_code (facts.spineHasCode_core member)
          by_cases ran : IsRanCall w = true
          · exact childSpan w member u next ran
          · have empty := nodeItems_noRan_credits key side (Bool.eq_false_iff.mpr ran)
            rcases parentNext_head next with ⟨pc, st, head, state⟩ | ⟨f, rs, pc, st, head, _⟩ |
              ⟨f, cr, raw, pc, st, head, _⟩
            · have recipient : w.start.context.recipient ≠ manager := by
                rw [spine_context F.run w member]
                exact other
              have kept := head_keeps manager w recipient protectedManager
              unfold HeadKeeps at kept
              rw [head] at kept
              refine FeeSpan.noChange empty fun k => ?_
              change sload manager u.start.state.world k = _
              rw [state]
              exact kept.sload_eq k
            · have done : IsDoneCall w = true := by rw [IsDoneCall, head]
              exact FeeSpan.noChange empty (parentNext_done_keeps done next protectedManager).sload_eq
            · exact (ran (by rw [IsRanCall, head])).elim
        rw [wholeFrameView_next next]
        exact stepSpan.append after
  exact walk _ F rfl (spine_self_mem F)

/-- The recorded call of a retained frame and its child items account for the raw change in
the tracked range's fee growth. Failed child calls keep the caller's words and earn no credits. -/
theorem retainedFrame_feeSpan {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    {key : PoolKey} {side : Side} {r : TickRange}
    (idListed : key.idPre ∈ listed) (poolListed : poolPre key ∈ listed)
    (loListed : tickPre key r.lo ∈ listed) (hiListed : tickPre key r.hi ∈ listed)
    (live : ∀ item ∈ everywhere (blockDid block), ∀ w ∈ item.worlds,
      0 < (tickInfo w key r.lo).liquidityGross ∧ 0 < (tickInfo w key r.hi).liquidityGross) :
    ∀ F : Frame.Run.Node, FrameEntryFacts F → Frame.rawFinished F.exit = true →
      (∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block)) →
      ∀ G, RelOn (managerHashed hist ++ listed) F.start.state.world G →
        ∀ (made : Call) resumed, made.message.context = F.start.context → made.start = F.start.state.world →
          made.ranCode = true → succeeded made.result = true → ∀ e, F.exit = .ok e →
            FeeSpan key side r F.start.state.world e.state.world
              (.call made (did F.run) resumed :: everywhere (did F.run)) := by
  let S := managerHashed hist ++ listed
  intro F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
    intro facts finished retained G initial made resumed context start ranCode success e exited
    have childCase : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
        ∀ G, RelOn S (nodeWorldN m) G →
          (∃ G', RelOn S (nodeWorldN u) G' ∧ KeepsPoolPrices S (nodeWorldN m) (nodeWorldN u)) ∧
          FeeSpan key side r (nodeWorldN m) (nodeWorldN u) (nodeItems m) := by
      intro m onSpine u resumes ran GM atM
      have code := facts.spineHasCode_core onSpine
      rcases m with ⟨running, out, run⟩
      cases run with
      | halt | callDoneEnd | callRanEnd => cases resumes
      | next | callDone => cases ran
      | @callRan _ f pending pc cr raw state _ stepped entered child returned rest =>
        let m : Frame.Run.Node := ⟨running, out, .callRan stepped entered child returned rest⟩
        let c : Frame.Run.Node := ⟨cr, raw, child⟩
        simp only [Frame.Run.Node.parentNext, Option.some.injEq] at resumes
        subst u
        have head : m.head = .callRan f cr raw pc state := rfl
        by_cases commits : Frame.settlementCommits f raw = true
        · obtain ⟨bytes, gas, sg, world, sub, trail, result⟩ := Frame.settlementCommits_iff.mp commits
          have childOf : Frame.Run.Node.Sub c m := List.mem_cons_self
          have smaller : Frame.Run.Node.lt c F := by
            by_cases same : m = F
            · exact .single (same ▸ childOf)
            · exact Relation.TransGen.trans (.single childOf)
                (((Frame.Run.Node.prefix_iff_mem_spine F m).mpr onSpine).lt same)
          have ok : succeeded (raw >>= settle f) = true := by rw [result]; rfl
          have childRetained : ∀ item ∈ everywhere (did child), item ∈ everywhere (blockDid block) := by
            intro item seen
            exact retained _ (everywhere_of_spine F.run onSpine item
              (everywhere_of_keptChild stepped entered child returned rest ok item seen))
          have entryWords := (callRan_entry_words (a := manager) head code).1
          have childFacts := facts.childAt onSpine child stepped entered
          have childFinishes := Frame.finished_of_settlementCommits commits
          obtain ⟨ex, rawExit, _⟩ := Except.bind_eq_ok result
          have startsRelated : RelOn S cr.state.world GM := relOn_sload entryWords atM
          obtain ⟨G', books, prices⟩ := retainedFrame_poolBooks inHistory separated c childFacts
            childFinishes childRetained GM startsRelated ex rawExit
          have exitKept := (return_keeps manager m f cr raw pc state head).1 ex rawExit commits
            (create_recipient_ne stepped code)
          refine ⟨⟨G', relOn_sload exitKept.sload_eq books, fun key listed nonzero =>
            KeepsPoolPrices.of_words (S := S) exitKept.sload_eq key listed
              (prices key listed (KeepsPoolPrices.of_words (S := S) entryWords key listed nonzero))⟩, ?_⟩
          let item : Call := ⟨some running.context, f.message, true, cr.state.world, raw >>= settle f⟩
          have fees := ih c smaller childFacts childFinishes childRetained GM startsRelated item state.world
            (Frame.enter_run_context entered).symm rfl rfl ok ex rawExit
          have shifted := fees.extendWords entryWords exitKept.sload_eq
          have noCredit : collect ([Item.step running].map (itemCredits key side)) = .ok [] := rfl
          have joined := shifted.insertNoCredits (left := []) (inserted := [Item.step running]) noCredit
          simpa only [List.nil_append, List.singleton_append, nodeItems, Frame.Run.Node.head, did,
            List.take_succ_cons, List.take_zero, ok, ↓reduceIte, everywhere, List.append_nil, item, c, m, nodeWorldN] using joined
        · have rollback := (undo_world_all m f cr raw pc state head (Bool.eq_false_iff.mpr commits)).2 manager
          have words : ∀ k, sload manager state.world k = sload manager (nodeWorldN m) k := by
            intro k
            unfold nodeWorldN sload
            rw [rollback.1]
          have failed : succeeded (raw >>= settle f) = false := by
            apply Bool.eq_false_iff.mpr
            intro ok
            exact commits (by exact ok)
          have empty : collect ((nodeItems m).map (itemCredits key side)) = .ok [] := by
            simp only [m, nodeItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero, failed,
              Bool.false_eq_true, ↓reduceIte, everywhere, List.nil_append, List.map_cons, List.map_nil,
              itemCredits, and_false, false_and, collect, Blanc.CL.Outcome.map, List.nil_append]
          exact ⟨poolBooks_of_words words atM, FeeSpan.noChange empty words⟩
    have resumeBooks : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
        ∀ G, RelOn S (nodeWorldN m) G →
          ∃ G', RelOn S (nodeWorldN u) G' ∧ KeepsPoolPrices S (nodeWorldN m) (nodeWorldN u) :=
      fun m member u next ran G books => (childCase m member u next ran G books).1
    by_cases isManager : F.start.context.recipient = manager
    · have frame : ManagerFrame F :=
        ⟨beq_iff_eq.mpr isManager, facts.executes isManager, facts.entered, facts.noStateGas⟩
      have view : ManagerCallOnView made F :=
        ⟨frame, finished, ranCode, success, congrArg CallContext.calldata context,
          congrArg CallContext.recipient context, start⟩
      obtain ⟨last, member, finishes, _, _, _, walk⟩ := retainedManager_spineWalk inHistory separated facts
        frame finished facts.sized retained resumeBooks initial
      have liveSpine : ∀ w ∈ Frame.Run.spine F.run,
          0 < (tickInfo (nodeWorldN w) key r.lo).liquidityGross ∧
          0 < (tickInfo (nodeWorldN w) key r.hi).liquidityGross := by
        intro w member
        exact live (.step w.start) (retained _ (mem_everywhere (spine_step_mem_did F.run w member)))
          (nodeWorldN w) List.mem_cons_self
      have fees := retainedManager_segments_feeSpan (side := side) (resumed := resumed) inHistory separated view facts
        retained walk initial idListed poolListed loListed hiListed liveSpine
        (fun m member u next ran G books => (childCase m member u next ran G books).2)
      exact fees.extendWords (fun _ => rfl) (finishNode_managerKept facts member finishes exited).sload_eq
    · have atSpine := poolBooks_nonManagerSpine facts isManager resumeBooks initial
      have fees := feeSpan_nonManager (key := key) (side := side) (r := r) facts isManager finished exited
        (fun m member u next ran => by
          obtain ⟨GM, books, _⟩ := atSpine m member
          exact (childCase m member u next ran GM books).2)
      have zero : itemCredits key side (.call made (did F.run) resumed) = .ok [] := by
        have noRun : RunsAs manager made.message.context = false := by
          rw [context]
          exact Bool.eq_false_iff.mpr (fun equal => isManager (beq_iff_eq.mp equal))
        simp only [itemCredits, noRun, Bool.false_eq_true, false_and, ↓reduceIte]
      have empty : collect ([Item.call made (did F.run) resumed].map (itemCredits key side)) = .ok [] := by
        rw [List.map_singleton, zero, collect]
        rfl
      simpa only [List.nil_append, List.singleton_append] using fees.insertNoCredits (left := []) empty

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-- Under the by-range tick premise, a recorded root accounts for its whole fee change with
the exact credits of its visible call tree. -/
theorem retainedRoot_feeSpan {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    {root : TopLevel.Execution} (inBlock : root ∈ block.body.executions)
    (entry : enterWith root.frame root.frame.checkpoint = .run root.running)
    (code : RootCodeAt root manager managerCode) (books : PoolBooksAtRoot (managerHashed hist ++ listed) root)
    {key : PoolKey} {side : Side} {r : TickRange}
    (idListed : key.idPre ∈ listed) (poolListed : poolPre key ∈ listed)
    (loListed : tickPre key r.lo ∈ listed) (hiListed : tickPre key r.hi ∈ listed)
    (live : ∀ item ∈ everywhere (blockDid block), ∀ w ∈ item.worlds,
      0 < (tickInfo w key r.lo).liquidityGross ∧ 0 < (tickInfo w key r.hi).liquidityGross) :
    FeeSpan key side r root.frame.checkpoint.world (settledWorld root) (everywhere [executionDid root]) := by
  refine recordedRoot_feeSpan entry code ?_
  intro commits ex rawExit
  obtain ⟨G, initial⟩ := books.1
  have succeeds : succeeded root.settled = true := commits
  have context := (Frame.enterWith_run entry).2.1
  exact retainedFrame_feeSpan inHistory separated idListed poolListed loListed hiListed live
    ⟨root.running, root.outcome, root.run⟩ (FrameEntryFacts.ofRoot inHistory inBlock code)
    (Frame.finished_of_settlementCommits commits) (everywhere_of_keptRoot inBlock succeeds) G initial
    ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩ (settledWorld root)
    context.symm rfl rfl succeeds ex rawExit

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof

private theorem FeeSpan.noStateChange {key : PoolKey} {side : Side} {r : TickRange} {before after : State}
    (words : StorageUnchanged manager before after) : FeeSpan key side r (stateWorld before) (stateWorld after) [] :=
  .noChange rfl (fun _ => by unfold sload stateWorld; rw [show (after.get manager).storage = _ from words])

private theorem topLevel_feeSpan {key : PoolKey} {side : Side} {r : TickRange} {input : TopLevel.Input}
    {run : TopLevel.Result} (noGas : input.message.context.block.rules.stateGas = none)
    (inputCode : InputCodeOK input) (code : input.checkpoint.world.state.getCode manager = managerCode)
    (noDeletion : manager ∉ input.checkpoint.selfDestructs) (accepted : TopLevel.run input = .ok run)
    (rootSpan : ∀ root, run.execution? = some root →
      enterWith root.frame root.frame.checkpoint = .run root.running → RootCodeAt root manager managerCode →
        FeeSpan key side r root.frame.checkpoint.world (settledWorld root) (everywhere [executionDid root])) :
    ((run.settlement input).state.getCode manager = managerCode ∧
      manager ∉ (run.settlement input).accountsToDelete) ∧
    FeeSpan key side r input.checkpoint.world (stateWorld (run.settlement input).state)
      (match run.execution? with | some root => everywhere [executionDid root] | none => []) := by
  have rootCode {root : TopLevel.Execution} (entered : run.execution? = some root) : RootCodeAt root manager managerCode :=
    topLevel_root_code_noStateGas managerCode_size_ne Owed.managerCode_not_designator noGas inputCode code accepted entered
  refine ⟨topLevel_settlement_code_noDeletion managerCode_size_ne Owed.managerCode_not_designator noGas
    inputCode code noDeletion accepted
    (fun _ entered v seen recipient => (code_in_root (rootCode entered) seen (beq_iff_eq.mpr recipient)).2.1), ?_⟩
  have contract : HoldsContractCode input.checkpoint.world manager := by
    change (input.checkpoint.world.state.getCode manager).size ≠ 0 ∧
      ¬ isValidDelegation (input.checkpoint.world.state.getCode manager)
    rw [code]
    exact ⟨managerCode_size_ne, Owed.managerCode_not_designator⟩
  rcases topLevel_settlement_storage contract noGas accepted with ⟨noRoot, keeps⟩ |
      ⟨root, entered, entry, before, after⟩
  · rw [noRoot]
    exact FeeSpan.noChange rfl (fun _ => by unfold sload stateWorld; rw [show _ = _ from keeps])
  · rw [entered]
    refine (rootSpan root entered entry (rootCode entered)).extendStorage before ?_
    change StorageUnchanged manager (settledWorld root).state (run.settlement input).state
    rw [after]
    exact StorageUnchanged.refl _ _

private theorem creditFold_storage {α : Type} (payments : List α) (payee : α → Address) (amount : α → U256)
    {s : State} (code : s.getCode manager = managerCode) :
    StorageUnchanged manager s (payments.foldl (fun s payment => s.addBalance (payee payment) (amount payment)) s) := by
  have kept := List.foldlRecOn (motive := fun st => st.getCode manager = managerCode ∧ StorageUnchanged manager s st)
    payments (fun s payment => s.addBalance (payee payment) (amount payment))
    ⟨code, StorageUnchanged.refl manager s⟩ (fun st ⟨coded, words⟩ payment _ => by
      have protectedAccount : st.Protected manager := by
        apply protected_of_code
        change (st.getCode manager).size ≠ 0
        rw [coded]
        exact managerCode_size_ne
      exact ⟨code_addBalance managerCode_size_ne coded _ _,
        words.trans (addBalance_storageUnchanged manager protectedAccount _ _)⟩)
  exact kept.2

private theorem system_feeSpan {key : PoolKey} {side : Side} {r : TickRange}
    {ctx : BlockContext} (noGas : ctx.rules.stateGas = none)
    {s : State} {address data run} (ran : SystemCall.run ctx s address (s.getCode address) data = .ok run)
      (coded : s.getCode manager = managerCode)
      (rootSpan : ∀ root, run.messageResult.execution? = some root →
        enterWith root.frame root.frame.checkpoint = .run root.running → RootCodeAt root manager managerCode →
          FeeSpan key side r root.frame.checkpoint.world (settledWorld root) (everywhere [executionDid root])) :
      FeeSpan key side r (stateWorld s) (stateWorld run.settlement.state)
        (match run.messageResult.execution? with | some root => everywhere [executionDid root] | none => []) := by
  obtain ⟨stateEq, atBlock, inputCode, noDelete, messageRan⟩ := systemRun_input ran
  obtain ⟨_, span⟩ := topLevel_feeSpan (by rw [atBlock, noGas]) inputCode (by rw [stateEq, coded])
    (noDelete manager) messageRan rootSpan
  exact span.extendStorage (by rw [StorageUnchanged, stateWorld, stateEq]) (StorageUnchanged.refl _ _)

private theorem transaction_feeSpan {key : PoolKey} {side : Side} {r : TickRange}
    {ctx : BlockContext} (noGas : ctx.rules.stateGas = none) {s : State} {bout output : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result}
    (ran : Transaction.run ctx s bout tx index = .ok (run, output))
    (code : s.getCode manager = managerCode)
    (rootSpan : ∀ root, run.messageResult.execution? = some root →
      enterWith root.frame root.frame.checkpoint = .run root.running → RootCodeAt root manager managerCode →
        FeeSpan key side r root.frame.checkpoint.world (settledWorld root) (everywhere [executionDid root])) :
    FeeSpan key side r (stateWorld s) (stateWorld run.state)
      (match run.messageResult.execution? with | some root => everywhere [executionDid root] | none => []) := by
  obtain ⟨admitted, prepared, preparedOk, entryEq, messageRan⟩ := transaction_run_input ran
  obtain ⟨inputCode, inputBlock, codeAtInput⟩ := transaction_prepare_code managerCode_size_ne code preparedOk
  obtain ⟨_, _, _, noDelete⟩ := transaction_prepare_start preparedOk
  have inputNoGas : run.entry.message.context.block.rules.stateGas = none := by rw [entryEq, inputBlock, noGas]
  obtain ⟨⟨settledCode, noDelete⟩, span⟩ := topLevel_feeSpan inputNoGas
    (entryEq.symm ▸ inputCode) (entryEq.symm ▸ codeAtInput) (entryEq.symm ▸ noDelete manager) messageRan rootSpan
  refine span.extendStorage ?_ ?_
  · rw [show (stateWorld s).state = s from rfl, entryEq]
    exact transaction_prepare_storageUnchanged (by rw [code]; exact managerCode_size_ne) preparedOk
  · change StorageUnchanged manager (run.messageResult.settlement run.entry).state run.state
    rw [← txSettledState_of_run ran]
    exact txSettledState_storageUnchanged managerCode_size_ne inputNoGas settledCode noDelete

private theorem withdrawals_feeSpan {key : PoolKey} {side : Side} {r : TickRange}
    {s : State} (payments : List Withdrawal) (code : s.getCode manager = managerCode) :
    FeeSpan key side r (stateWorld s) (stateWorld (processWithdrawalsState s payments)) [] := by
  apply FeeSpan.noStateChange
  change StorageUnchanged manager s (payments.foldl withdrawalStep s)
  have kept := List.foldlRecOn (motive := fun st => st.getCode manager = managerCode ∧ StorageUnchanged manager s st)
    payments withdrawalStep ⟨code, StorageUnchanged.refl manager s⟩ (fun st ⟨coded, words⟩ payment _ => by
      have protectedAccount : st.Protected manager := by
        apply protected_of_code
        change (st.getCode manager).size ≠ 0
        rw [coded]
        exact managerCode_size_ne
      unfold withdrawalStep
      exact ⟨code_addBalance managerCode_size_ne coded _ _,
        words.trans (addBalance_storageUnchanged manager protectedAccount _ _)⟩)
  exact kept.2

private theorem rewards_feeSpan {key : PoolKey} {side : Side} {r : TickRange}
    {s : State} (coinbase : Address) (reward : Nat) (payments : List (Address × Nat))
    (code : s.getCode manager = managerCode) :
    FeeSpan key side r (stateWorld s) (stateWorld (creditAll payments (s.addBalance coinbase reward.toU256))) [] := by
  let credited := s.addBalance coinbase reward.toU256
  have creditedCode : credited.getCode manager = managerCode := code_addBalance managerCode_size_ne code _ _
  have protectedAccount : s.Protected manager := by
    apply protected_of_code
    change (s.getCode manager).size ≠ 0
    rw [code]
    exact managerCode_size_ne
  have balance := addBalance_storageUnchanged manager protectedAccount coinbase reward.toU256
  have rest : StorageUnchanged manager credited (creditAll payments credited) :=
    creditFold_storage (s := credited) payments Prod.fst (fun p => p.2.toU256) creditedCode
  exact FeeSpan.noStateChange (balance.trans rest)

private theorem recordedOperation_feeSpan {key : PoolKey} {side : Side} {r : TickRange} {ctx : BlockContext}
    (noGas : ctx.rules.stateGas = none) {before after : Body.InterimResult} {op record}
    (accepted : Body.stepRecorded ctx before op = .ok (record, after))
    (code : before.state.getCode manager = managerCode)
    (rootSpan : ∀ root, record.execution? = some root →
      enterWith root.frame root.frame.checkpoint = .run root.running → RootCodeAt root manager managerCode →
        FeeSpan key side r root.frame.checkpoint.world (settledWorld root) (everywhere [executionDid root])) :
    after.state.getCode manager = managerCode ∧
      FeeSpan key side r (stateWorld before.state) (stateWorld after.state) (operationItems record) := by
  have codeAtRoot {root : TopLevel.Execution} (entered : record.execution? = some root) : RootCodeAt root manager managerCode :=
    stepRun_root_code managerCode_size_ne Owed.managerCode_not_designator noGas code accepted entered
  have codeAfter := (stepRun_code_noDeletion managerCode_size_ne Owed.managerCode_not_designator noGas code accepted
    (fun _ entered v seen recipient => (code_in_root (codeAtRoot entered) seen (beq_iff_eq.mpr recipient)).2.1)).1
  refine ⟨codeAfter, ?_⟩
  cases op with
  | transaction tx index =>
    simp only [Body.stepRecorded, Body.stepWith] at accepted
    obtain ⟨⟨run, output⟩, ran, accepted⟩ := Except.bind_eq_ok accepted
    cases accepted
    exact transaction_feeSpan noGas ran code rootSpan
  | systemCall target data index =>
    simp only [Body.stepRecorded, Body.stepWith] at accepted
    obtain ⟨bytes, _, accepted⟩ := Except.bind_eq_ok accepted
    obtain ⟨run, ran, accepted⟩ := Except.bind_eq_ok accepted
    cases accepted
    exact system_feeSpan noGas (Except.mapError_eq_ok_iff.mp ran) code rootSpan
  | requestCall kind target index =>
    simp only [Body.stepRecorded, Body.stepWith] at accepted
    obtain ⟨run, ran, accepted⟩ := Except.bind_eq_ok accepted
    cases accepted
    exact system_feeSpan noGas (requestCall_native ran) code rootSpan
  | withdrawals payments index =>
    simp only [Body.stepRecorded, Body.stepWith] at accepted
    cases accepted
    exact withdrawals_feeSpan (s := before.state) payments code
  | rewards coinbase reward payments =>
    simp only [Body.stepRecorded, Body.stepWith] at accepted
    cases accepted
    exact rewards_feeSpan (s := before.state) coinbase reward payments code
  | depositRequests | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at accepted
    obtain ⟨_, _, accepted⟩ := Except.bind_eq_ok accepted
    cases accepted
    exact FeeSpan.noStateChange (StorageUnchanged.refl _ _)
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at accepted
    cases accepted
    exact FeeSpan.noStateChange (StorageUnchanged.refl _ _)

/-- The by-range fee-accrual precursor derived from the native recorded call view. -/
theorem v4_fees_accrue_by_range_native : v4_fees_accrue_by_range := by
  intro hist forks key r side k m n ordered nIn fresh before live separated
  let listed := [key.idPre, poolPre key, tickPre key r.lo, tickPre key r.hi]
  have spare : NoSlotCollision hist listed.toFinset := managerHashesApart_iff.mp separated
  have books := poolBooks_fromFresh forks spare fresh
  have idListed : key.idPre ∈ listed := List.mem_cons_self
  have poolListed : poolPre key ∈ listed := List.mem_cons_of_mem _ List.mem_cons_self
  have loListed : tickPre key r.lo ∈ listed := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hiListed : tickPre key r.hi ∈ listed :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  apply feeAccrual_of_blocks (side := side) (r := r) ?_ nIn ordered
  intro j jIn after through
  cases j with
  | zero => omega
  | succ i =>
    let block := hist.runs[i + 1]
    have blockMem : block ∈ hist.runs := List.getElem_mem _
    have atParent : block.parent.state.getCode manager = managerCode := by
      have boundary := consecutive_block_boundary hist.isHistory i jIn
      rw [show block.parent = _ from boundary.symm]
      exact (books i (by omega) (by omega)).1.1
    have rootBooks := (books (i + 1) jIn (by omega)).2 (by omega)
    have localLive : ∀ item ∈ everywhere (blockDid block), ∀ w ∈ item.worlds,
        0 < (tickInfo w key r.lo).liquidityGross ∧ 0 < (tickInfo w key r.hi).liquidityGross :=
      fun item seen w observed => live item (mem_didAfter_of_block jIn after through seen) w observed
    have noGas : (initBlockContext block.fork block.parent block.block.header).rules.stateGas = none :=
      forks.noStateGas block blockMem
    exact feeSpan_recordedBlock (At := fun s => s.getCode manager = managerCode) block atParent
      (fun accepted inBody coded => recordedOperation_feeSpan noGas accepted coded
        (fun root entered entry code => by
          have inBlock : root ∈ block.body.executions := List.mem_filterMap.mpr ⟨_, inBody, entered⟩
          exact retainedRoot_feeSpan blockMem spare inBlock entry code (rootBooks root inBlock)
            idListed poolListed loListed hiListed localLive))

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof Blanc.Lift Blanc.Lift.Keys
open Blanc.Lift.UniswapV4.PoolManager

private theorem slot0Spine_avoids_tickGross {F : Frame.Run.Node} {T : List Bytes}
    {O : NodeOb} (spine : SpineHist O [] F) {owner key : PoolKey} {t : Int}
    (storeSlot : ∀ {H v}, O.sstore H v → poolPre owner ∈ H ∧ SStoreKey v = (poolBase owner).toU256)
    (apart : PreApart T) (pool : poolPre key ∈ T) (listed : tickPre key t ∈ T)
    (included : ∀ b ∈ (Frame.Run.spine F.run).filterMap (fun y => hashedAt? (bare y)), b ∈ T)
    {w : Frame.Run.Node} (member : w ∈ Frame.Run.spine F.run) (store : IsSStoreNode w) :
    (SStoreKey w).toNat ≠ hashSlot (tickPre key t) 0 := by
  obtain ⟨j, _, atStore⟩ := spine.mem member
  obtain ⟨ownerPool, sameKey⟩ := storeSlot (atStore.1 store)
  have bound : poolBase owner < 2 ^ 256 := hashSlot_lt (poolPre owner) 0
  rw [sameKey, U256.toNat_toU256_of_lt bound, poolBase]
  intro collision
  rw [List.nil_append] at ownerPool
  obtain ⟨node, earlier, hashed⟩ := List.mem_filterMap.mp ownerPool
  have ownerListed := included _ (List.mem_filterMap.mpr ⟨node, List.mem_of_mem_take earlier, hashed⟩)
  have zeroOff : 0 ∈ slotOffsets := mem_slotOffsets (by decide)
  obtain ⟨preEq, _⟩ := apart.1 _ ownerListed _ listed 0 zeroOff 0 zeroOff collision
  have baseEq := congrArg (fun x => Blanc.V4.Proof.wordAt x 1) preEq.symm
  rw [preBase_tickPre, preBase_poolPre] at baseEq
  exact apart.2 _ pool 4 (mem_slotOffsets (by decide)) 6 (by decide) baseEq

/-- Successful manager segments outside `modifyLiquidity` never store to a listed tick's
packed gross/net slot. This uses each entry's concrete store-key certificate. -/
theorem retainedSegment_nonModify_avoids_tickGross {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    (retained : ∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block))
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (start : SegStartDone F prev n)
    (nonModify : calldataSelector F.start.context.calldata ≠ 0x5a6bcfda)
    {key : PoolKey} {t : Int} (pool : poolPre key ∈ listed) (tick : tickPre key t ∈ listed) :
    ∀ w ∈ segNodes n m, IsSStoreNode w → (SStoreKey w).toNat ≠ hashSlot (tickPre key t) 0 := by
  let S := managerHashed hist ++ listed
  let T := S ++ constantPres
  have apart : PreApart T := by
    apply separated.preApart
    intro pre member
    simp only [T, S, List.mem_append, Finset.mem_toList, List.mem_toFinset] at member ⊢
    exact member
  have poolT : poolPre key ∈ T := List.mem_append_left _ (List.mem_append_right _ pool)
  have tickT : tickPre key t ∈ T := List.mem_append_left _ (List.mem_append_right _ tick)
  have hashes : ∀ b ∈ (Frame.Run.spine F.run).filterMap (fun y => hashedAt? (bare y)), b ∈ T := by
    intro pre member
    obtain ⟨node, inFrame, hashed⟩ := List.mem_filterMap.mp member
    exact List.mem_append_left _ (List.mem_append_left _
      (spine_hashes_mem_managerHashed inHistory retained frame.runsAs node inFrame pre hashed))
  have subset : ∀ w ∈ segNodes n m, w ∈ Frame.Run.spine F.run :=
    fun _ member => mem_spine_trans start.mem (List.mem_of_mem_take member)
  by_cases swap : calldataSelector F.start.context.calldata = selSwap
  · have prior := priorFrameHashes_of_retained inHistory retained frame.runsAs listed (n := n)
    refine swap_segment_avoids_tickGross frame finished swap start.mem prior apart ?_ poolT tickT
    intro pre member
    rcases List.mem_append.mp member with earlier | current
    · exact List.mem_append_left _ earlier
    · obtain ⟨node, observed, hashed⟩ := List.mem_filterMap.mp current
      exact hashes pre (List.mem_filterMap.mpr ⟨node, subset _ observed, hashed⟩)
  intro w member store
  have inFrame := subset _ member
  rcases F with ⟨r, out, run⟩
  rcases out with _ | ⟨o, state⟩ | _ | _ <;> simp only [Frame.rawFinished, Bool.false_eq_true] at finished
  have stops : Stops (.finished o state) := trivial
  have runsAs := beq_iff_eq.mp frame.runsAs
  have storeIsSlot0 {O : NodeOb} (spine : SpineHist O [] ⟨r, .ok (.finished o state), run⟩)
      (toSlot : ∀ {H v}, O.sstore H v → H = [(calldataKey r.context.calldata 0).idPre,
        poolPre (calldataKey r.context.calldata 0)] ∧
        SStoreKey v = (poolBase (calldataKey r.context.calldata 0)).toU256) :
      (SStoreKey w).toNat ≠ hashSlot (tickPre key t) 0 :=
    slot0Spine_avoids_tickGross spine (fun attr => by
      obtain ⟨history, slot⟩ := toSlot attr
      exact ⟨by rw [history]; exact List.mem_cons_of_mem _ List.mem_cons_self, slot⟩)
      apart poolT tickT hashes inFrame store
  by_cases init : calldataSelector r.context.calldata = selInitialize
  · exact storeIsSlot0 (initialize_spineHist frame.code frame.entered runsAs frame.noStateGas rfl stops init)
      (fun attr => ⟨attr.1, attr.2.1⟩)
  by_cases protocol : calldataSelector r.context.calldata = selSetProtocolFee
  · exact storeIsSlot0 (setProtocolFee_spineHist frame.code frame.entered runsAs rfl stops protocol)
      (fun attr => ⟨attr.1, attr.2.1⟩)
  by_cases dynamic : calldataSelector r.context.calldata = selUpdateDynamicLPFee
  · exact storeIsSlot0 (updateDynamicLPFee_spineHist frame.code frame.entered runsAs rfl stops dynamic)
      (fun attr => ⟨attr.1, attr.2.1⟩)
  by_cases donate : calldataSelector r.context.calldata = selDonate
  · exact donate_spine_avoids_tickGross (frame.code.trans code_eq_managerCode.symm) frame.entered.pc
      stops frame.entered.stack donate run apart hashes poolT tickT w inFrame store
  have other : selectorOf r ∉ poolSelWords := by
    intro known
    have nat := List.mem_map_of_mem (f := U256.toNat) known
    rw [show selectorOf r = managerSelectorWord r.context from rfl, managerSelectorWord_toNat] at nat
    rw [show poolSelWords.map U256.toNat =
      [selInitialize, 0x5a6bcfda, selSwap, selDonate, selSetProtocolFee, selUpdateDynamicLPFee]
      from by decide +kernel] at nat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at nat
    rcases nat with h | h | h | h | h | h
    · exact init h
    · exact nonModify h
    · exact swap h
    · exact donate h
    · exact protocol h
    · exact dynamic h
  have shape : tickPre key t = poolPre key ∨
      ∃ a l, a.length = 32 ∧ l < 8 ∧ tickPre key t = mapPre a (hashSlot (poolPre key) l) :=
    .inr ⟨intWord t, 4, U256.length_toBytes _, by decide, by unfold tickPre; rw [Blanc.V4.Proof.poolBase_add]⟩
  exact manager_sstore_ne_poolWord (frame.code.trans code_eq_managerCode.symm) frame.entered.pc stops
    frame.entered.stack other run hashes apart poolT tickT shape w inFrame store 0 (mem_slotOffsets (by decide))

/-- The gross liquidity of a tracked tick stays constant at every instruction of a
retained manager segment that is not executing `modifyLiquidity`. -/
theorem retainedSegment_nonModify_tickGross {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    (retained : ∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block))
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (start : SegStartDone F prev n) (finish : SegEndN n m)
    (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (nonModify : calldataSelector F.start.context.calldata ≠ 0x5a6bcfda)
    {key : PoolKey} {t : Int} (pool : poolPre key ∈ listed) (tick : tickPre key t ∈ listed) :
    ∀ w ∈ segNodes n m, (tickInfo (nodeWorldN w) key t).liquidityGross =
      (tickInfo (nodeWorldN n) key t).liquidityGross := by
  let slot := hashSlot (tickPre key t) 0
  have avoids := retainedSegment_nonModify_avoids_tickGross (m := m)
    inHistory separated retained frame finished start nonModify pool tick
  have kept := segment_storage_invariant finish (a := manager) (k := slot.toU256)
    (P := fun word => word = (n.start.state.world.state.get manager).storage.get slot.toU256)
    code rfl (fun w member _ store _ same => (avoids w member store (by
      rw [same, U256.toNat_toU256_of_lt (show slot < 2 ^ 256 from hashSlot_lt _ _)])).elim)
  intro w member
  exact congrArg (fun word : U256 => bits word.toNat 0 128) (kept w member)

end Blanc.V4.Headline

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof Blanc.Lift Blanc.Lift.Keys
open Blanc.Lift.UniswapV4.PoolManager (mem_spine_trans segNodes_reachesEnd)

/-- The list through the end node is the spine prefix preceding that node, with the
end node included. -/
private theorem segNodes_of_spineSplit {n m : Frame.Run.Node} {earlierNodes : List Frame.Run.Node}
    (split : Frame.Run.spine n.run = earlierNodes ++ Frame.Run.spine m.run) :
    segNodes n m = earlierNodes ++ [m] := by
  unfold segNodes
  rw [split, List.length_append, Nat.add_sub_cancel, List.take_length_add_append]
  congr 1
  cases next : m.parentNext with
  | none => rw [spine_of_parentNext_none next]; rfl
  | some after => rw [spine_of_parentNext_some next]; rfl

/-- Every instruction of the manager's spine belongs to a segment with known pool books
at both boundaries. The end of a ran call's segment precedes its continuation. -/
theorem RelatedSegments.covers {S : List Bytes} {F n last : Frame.Run.Node}
    {prev : Option Frame.Run.Node} (walk : RelatedSegments S F prev n last)
    {w : Frame.Run.Node} (observed : w ∈ Frame.Run.spine n.run) :
    ∃ prev' lo hi, RelatedSegment S F prev' lo hi ∧ w ∈ segNodes lo hi := by
  induction walk with
  | @finish prev n m segment finishes =>
    have atEnd : m.parentNext = none := by
      rcases m with ⟨r, out, run⟩
      cases run <;> first | rfl | cases finishes
    obtain ⟨earlierNodes, split⟩ := spine_split_of_mem segment.finish.1
    refine ⟨prev, n, m, segment, ?_⟩
    rw [segNodes_of_spineSplit split]
    rwa [split, spine_of_parentNext_none atEnd] at observed
  | @next prev n m u last segment edge tail ih =>
    obtain ⟨earlierNodes, split⟩ := spine_split_of_mem segment.finish.1
    rw [split, List.mem_append] at observed
    rcases observed with prior | fromEnd
    · exact ⟨prev, n, m, segment, by rw [segNodes_of_spineSplit split]; exact List.mem_append_left _ prior⟩
    · rcases edge with ⟨rfl, _⟩ | ⟨next, _⟩
      · exact ih fromEnd
      · rw [spine_of_parentNext_some next, List.mem_cons] at fromEnd
        rcases fromEnd with rfl | after
        · exact ⟨prev, n, w, segment, by rw [segNodes_of_spineSplit split]; exact List.mem_append_right _ List.mem_cons_self⟩
        · exact ih after

/-- An instruction that ran a child is a segment boundary, where the pool books are related. -/
theorem RelatedSegments.ranBooks {S : List Bytes} {F n last : Frame.Run.Node}
    {prev : Option Frame.Run.Node} (walk : RelatedSegments S F prev n last)
    {w : Frame.Run.Node} (member : w ∈ Frame.Run.spine n.run) (ran : IsRanCall w = true) :
    ∃ G, RelOn S (nodeWorldN w) G := by
  obtain ⟨prev', lo, hi, segment, inside⟩ := walk.covers member
  have endHere : w = hi := by
    by_contra ne
    have atSpine : w ∈ Frame.Run.spine lo.run := List.mem_of_mem_take inside
    have reaches := segNodes_reachesEnd segment.finish inside
    rcases segment.finish.2.2.2 w atSpine reaches ne with quiet | ⟨_, done⟩
    · rw [(isRanCall_isCallNode ran).1, Bool.true_or] at quiet
      cases quiet
    · rw [(isRanCall_isCallNode ran).2] at done
      cases done
  exact endHere.symm ▸ segment.atEnd

/-- The gross liquidity of the two ticks bounding one position. -/
private def PositionTicksLive (x : Pos) (w : World) : Prop :=
  0 < (tickInfo w x.key x.lo).liquidityGross ∧ 0 < (tickInfo w x.key x.hi).liquidityGross

/-- Turn the books at a related boundary into live tick facts using the position's observed
liquidity at that boundary. -/
private theorem PositionTicksLive.of_books {S : List Bytes} {w : World} {x : Pos}
    (listed : ∀ pre ∈ x.readPre, pre ∈ S) (held : 0 < positionLiquidity w x)
    (books : ∃ G, RelOn S w G) : PositionTicksLive x w := by
  obtain ⟨_, related⟩ := books
  exact (position_ticks_of_relOn related listed held).2

/-- Positive gross at both related boundaries gives live ticks throughout each manager segment. -/
private theorem RelatedSegments.positionTicksLive {S : List Bytes} {F last : Frame.Run.Node}
    {x : Pos} (walk : RelatedSegments S F none F last)
    (listed : ∀ pre ∈ x.readPre, pre ∈ S)
    (loListed : tickPre x.key x.lo ∈ x.readPre) (hiListed : tickPre x.key x.hi ∈ x.readPre)
    (held : ∀ v ∈ Frame.Run.spine F.run, 0 < positionLiquidity (nodeWorldN v) x)
    (localGross : ∀ {prev n m}, RelatedSegment S F prev n m → ∀ t : Int, tickPre x.key t ∈ x.readPre →
      0 < (tickInfo (nodeWorldN n) x.key t).liquidityGross →
      0 < (tickInfo (nodeWorldN m) x.key t).liquidityGross →
      ∀ w ∈ segNodes n m, 0 < (tickInfo (nodeWorldN w) x.key t).liquidityGross) :
    ∀ w ∈ Frame.Run.spine F.run, PositionTicksLive x (nodeWorldN w) := by
  intro w observed
  obtain ⟨prev, lo, hi, segment, inside⟩ := walk.covers observed
  have liveLo := PositionTicksLive.of_books listed (held lo segment.start.mem) segment.atStart
  have liveHi := PositionTicksLive.of_books listed
    (held hi (mem_spine_trans segment.start.mem segment.finish.1)) segment.atEnd
  exact ⟨localGross segment x.lo loListed liveLo.1 liveHi.1 w inside,
    localGross segment x.hi hiListed liveLo.2 liveHi.2 w inside⟩

/-- A tracked tick with positive gross at both ends of a retained `modifyLiquidity` segment
has positive gross at each recorded instruction. -/
def ModifyLiquidityTickGrossLaw : Prop :=
  ∀ {hist : History} {block : Block.Run hist.cfg}, block ∈ hist.runs →
    ∀ {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node} {listed : List Bytes},
      NoSlotCollision hist listed.toFinset →
      (∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block)) →
      ManagerFrame F → Frame.rawFinished F.exit = true → FrameSized F →
      SegStartDone F prev n → SegEndN n m →
      ((nodeWorldN n).state.get manager).code.size ≠ 0 →
      calldataSelector F.start.context.calldata = 0x5a6bcfda →
      ∀ {key : PoolKey} {t : Int}, poolPre key ∈ listed → tickPre key t ∈ listed →
        0 < (tickInfo (nodeWorldN n) key t).liquidityGross →
        0 < (tickInfo (nodeWorldN m) key t).liquidityGross →
        ∀ w ∈ segNodes n m, 0 < (tickInfo (nodeWorldN w) key t).liquidityGross

private theorem PositionTicksLive.of_words {x : Pos} {before after : World}
    (words : ∀ k, sload manager after k = sload manager before k) (live : PositionTicksLive x before) :
    PositionTicksLive x after := by
  simpa only [PositionTicksLive, tickInfo, words] using live

private theorem PositionTicksLive.step {x : Pos} {r : Frame.Running}
    (live : PositionTicksLive x r.state.world) : ∀ w ∈ (Item.step r).worlds, PositionTicksLive x w := by
  intro w member
  change w ∈ [r.state.world] at member
  obtain rfl := List.mem_singleton.mp member
  exact live

private theorem PositionTicksLive.call {x : Pos} {made : Call} {inside : List Item} {after : World}
    (entry : PositionTicksLive x made.start) (exit : PositionTicksLive x after) :
    ∀ w ∈ (Item.call made inside after).worlds, PositionTicksLive x w := by
  intro w member
  change w ∈ [made.start, after] at member
  rcases List.mem_cons.mp member with rfl | later
  · exact entry
  · obtain rfl := List.mem_singleton.mp later
    exact exit

/-- A successful retained frame has live ticks throughout all worlds its recorded items
show, from the local law for the modifying manager segment and the related pool books. -/
private theorem retainedFrame_positionTicksLive
    (modifyGross : ModifyLiquidityTickGrossLaw)
    {hist : History} {block : Block.Run hist.cfg} (inHistory : block ∈ hist.runs)
    {x : Pos} (separated : NoSlotCollision hist x.readPre.toFinset)
    (held : ∀ item ∈ everywhere (blockDid block), ∀ w ∈ item.worlds, 0 < positionLiquidity w x) :
    ∀ F : Frame.Run.Node, FrameEntryFacts F → Frame.rawFinished F.exit = true →
      (∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block)) →
      ∀ G, RelOn (managerHashed hist ++ x.readPre) F.start.state.world G →
      ∀ item ∈ everywhere (did F.run), ∀ w ∈ item.worlds, PositionTicksLive x w := by
  let S := managerHashed hist ++ x.readPre
  have listed : ∀ p ∈ x.readPre, p ∈ S := fun _ member => List.mem_append_right _ member
  have poolListed : poolPre x.key ∈ x.readPre := by simp only [Pos.readPre, List.mem_cons, true_or, or_true]
  have loListed : tickPre x.key x.lo ∈ x.readPre := by simp only [Pos.readPre, List.mem_cons, true_or, or_true]
  have hiListed : tickPre x.key x.hi ∈ x.readPre := by simp only [Pos.readPre, List.mem_cons, true_or, or_true]
  intro F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
    intro facts finished retained G initial
    have holdsAt : ∀ v ∈ Frame.Run.spine F.run, 0 < positionLiquidity (nodeWorldN v) x := by
      intro v member
      exact held (.step v.start) (retained _ (mem_everywhere (spine_step_mem_did F.run v member)))
        (nodeWorldN v) List.mem_cons_self
    have resumeBooks := frame_resumeBooks facts retained
      (fun c _ entry finished seen G related =>
        retainedFrame_poolBooks inHistory separated c entry finished seen G related)
    have atSpine :
        (∀ v ∈ Frame.Run.spine F.run, PositionTicksLive x (nodeWorldN v)) ∧
        ∀ v ∈ Frame.Run.spine F.run, IsRanCall v = true → ∃ G, RelOn S (nodeWorldN v) G := by
      by_cases recipient : F.start.context.recipient = manager
      · have frame : ManagerFrame F :=
          ⟨beq_iff_eq.mpr recipient, facts.executes recipient, facts.entered, facts.noStateGas⟩
        obtain ⟨last, _, _, _, _, _, walk⟩ := retainedManager_spineWalk inHistory separated facts
          frame finished facts.sized retained resumeBooks initial
        refine ⟨walk.positionTicksLive listed loListed hiListed holdsAt ?_, fun v member ran => walk.ranBooks member ran⟩
        intro prev n m segment t tracked positive atEnd w inside
        by_cases selector : calldataSelector F.start.context.calldata = 0x5a6bcfda
        · exact modifyGross inHistory separated retained frame finished facts.sized segment.start segment.finish
            (facts.spineHasCode_core segment.start.mem) selector poolListed tracked positive atEnd w inside
        · have same := retainedSegment_nonModify_tickGross inHistory separated retained frame finished
            segment.start segment.finish (facts.spineHasCode_core segment.start.mem) selector poolListed tracked w inside
          exact same.symm ▸ positive
      · have books := poolBooks_nonManagerSpine facts recipient resumeBooks initial
        exact ⟨fun v member => PositionTicksLive.of_books listed (holdsAt v member)
          (by obtain ⟨G', related, _⟩ := books v member; exact ⟨G', related⟩),
          fun v member _ => by obtain ⟨G', related, _⟩ := books v member; exact ⟨G', related⟩⟩
    intro item seen
    rw [everywhere_did_eq_spine] at seen
    obtain ⟨v, member, atNode⟩ := List.mem_flatMap.mp seen
    have here := atSpine.1 v member
    have afterNext {u : Frame.Run.Node} (resumes : v.parentNext = some u) : PositionTicksLive x (nodeWorldN u) :=
      atSpine.1 u (mem_spine_trans member (by
        rw [spine_of_parentNext_some resumes]; exact List.mem_cons_of_mem _ (spine_self_mem u)))
    have code := facts.spineHasCode_core member
    rcases v with ⟨r, out, run⟩
    cases run with
    | halt | next | callDoneEnd | callRanEnd =>
      simp only [nodeItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero,
        everywhere, List.mem_singleton] at atNode
      subst item
      exact here.step
    | @callDone _ f pending pc result state _ stepped entered returned rest =>
      let v : Frame.Run.Node := ⟨r, out, .callDone stepped entered returned rest⟩
      have head : v.head = .callDone f result pc state := rfl
      have started : PositionTicksLive x f.enteredWorld :=
        PositionTicksLive.of_words (callDone_entry_words (a := manager) head) here
      have resumed : PositionTicksLive x state.world := afterNext (u := ⟨_, out, rest⟩) rfl
      simp only [nodeItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero,
        everywhere, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at atNode
      rcases atNode with rfl | rfl
      · exact here.step
      · exact PositionTicksLive.call (made := ⟨some r.context, f.message, false, f.enteredWorld, result⟩)
          (inside := []) (after := state.world) started resumed
    | @callRan _ f pending pc cr raw state _ stepped entered child returned rest =>
      let v : Frame.Run.Node := ⟨r, out, .callRan stepped entered child returned rest⟩
      let c : Frame.Run.Node := ⟨cr, raw, child⟩
      have head : v.head = .callRan f cr raw pc state := rfl
      have entryWords := (callRan_entry_words (a := manager) head code).1
      have started : PositionTicksLive x cr.state.world := PositionTicksLive.of_words entryWords here
      have resumed : PositionTicksLive x state.world := afterNext (u := ⟨_, out, rest⟩) rfl
      simp only [nodeItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero,
        everywhere, List.append_nil, List.mem_cons] at atNode
      rcases atNode with rfl | rfl | childItem
      · exact here.step
      · exact PositionTicksLive.call (made := ⟨some r.context, f.message, true, cr.state.world, raw >>= settle f⟩)
          (inside := if succeeded (raw >>= settle f) then did child else []) (after := state.world) started resumed
      · by_cases ok : succeeded (raw >>= settle f) = true
        · rw [ite_eq_left ok] at childItem
          have smaller : Frame.Run.Node.lt c F := by
            have childOf : Frame.Run.Node.Sub c v := List.mem_cons_self
            by_cases same : v = F
            · exact .single (same ▸ childOf)
            · exact Relation.TransGen.trans (.single childOf)
                (((Frame.Run.Node.prefix_iff_mem_spine F v).mpr member).lt same)
          have childRetained : ∀ item ∈ everywhere (did child), item ∈ everywhere (blockDid block) :=
            fun item shown => retained _ (everywhere_of_spine F.run member item
              (everywhere_of_keptChild stepped entered child returned rest ok item shown))
          obtain ⟨GV, books⟩ := atSpine.2 v member rfl
          exact ih c smaller (facts.childAt member child stepped entered)
            (Frame.finished_of_settlementCommits ok) childRetained GV (relOn_sload entryWords books) item childItem
        · rw [ite_eq_right ok, everywhere] at childItem
          exact (List.not_mem_nil childItem).elim

/-- The instruction-level tick gross law supplies the held-liquidity obligation of the
approved fee-accrual statement, through the native recorded call view. -/
theorem heldLiquidityKeepsTicks_of_modifyGross (modifyGross : ModifyLiquidityTickGrossLaw) :
    HeldLiquidityKeepsTicks := by
  intro hist forks x ordered k m n mn nIn fresh km held apart item inInterval w observed
  have separated := managerHashesApart_iff.mp apart
  obtain ⟨j, jIn, after, within, inBlock⟩ := mem_didAfter inInterval
  let block := hist.runs[j]
  have blockMem : block ∈ hist.runs := List.getElem_mem _
  have afterFresh : k < j := by omega
  obtain ⟨root, inBody, inRoot⟩ := mem_everywhere_blockDid.mp inBlock
  have code := (managerCodeFromFresh forks fresh j jIn (Nat.le_of_lt afterFresh)).2 afterFresh root inBody
  have books := (poolBooks_fromFresh forks separated fresh j jIn (Nat.le_of_lt afterFresh)).2 afterFresh root inBody
  have heldBlock : ∀ item ∈ everywhere (blockDid block), ∀ w ∈ item.worlds, 0 < positionLiquidity w x :=
    fun item seen w member => held.2 item (mem_didAfter_of_block jIn after within seen) w member
  have listed : ∀ p ∈ x.readPre, p ∈ managerHashed hist ++ x.readPre :=
    fun _ member => List.mem_append_right _ member
  have rootSeen : executionDid root ∈ everywhere (blockDid block) :=
    mem_everywhere (List.mem_map_of_mem (f := executionDid) inBody)
  have entryLive : PositionTicksLive x root.running.state.world :=
    PositionTicksLive.of_books listed (heldBlock _ rootSeen _ List.mem_cons_self) books.1
  have endLive : PositionTicksLive x (settledWorld root) := PositionTicksLive.of_books listed
    (heldBlock _ rootSeen _ (List.mem_cons_of_mem _ List.mem_cons_self)) books.2
  simp only [executionDid, everywhere, List.append_nil, List.mem_cons] at inRoot
  rcases inRoot with rfl | inside
  · exact PositionTicksLive.call (made := ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩)
      (inside := if succeeded root.settled then did root.run else []) (after := settledWorld root)
      entryLive endLive w observed
  · by_cases ok : succeeded root.settled = true
    · rw [ite_eq_left ok] at inside
      obtain ⟨G, initial⟩ := books.1
      exact retainedFrame_positionTicksLive modifyGross blockMem separated heldBlock
        ⟨root.running, root.outcome, root.run⟩ (FrameEntryFacts.ofRoot blockMem inBody code)
        (Frame.finished_of_settlementCommits ok) (everywhere_of_keptRoot inBody ok) G initial item inside w observed
    · rw [ite_eq_right ok, everywhere] at inside
      exact (List.not_mem_nil inside).elim

end Blanc.V4.Headline

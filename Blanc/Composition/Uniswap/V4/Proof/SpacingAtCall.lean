import Blanc.Composition.Uniswap.V4.Proof.CallTriedReached
import Blanc.Composition.Uniswap.V4.Proof.CallTriedCodeFacts
import Blanc.Composition.Uniswap.V4.Proof.FeesOwedInProgress
import Blanc.Composition.Uniswap.V4.Proof.IntegritySpanBlocks
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallBooks
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalDeltaCount
import Blanc.Composition.Uniswap.V4.Proof.ZeroSpacingNoLiquidity

/-!
# The pool of a position read where a call starts has a nonzero tick spacing

Goal `blanc-uniswap-line-v1`, brief `v4-mac-dropspacing-20261212` (user decision of 2026-12-12:
the tick spacing is proved, not a premise). The call statements read the position where a call
tried in a block's next transaction starts (`ReadyAt`), in the middle of a block. There it holds
liquidity (`AskFits`), and a position under a pool of tick spacing zero holds none.

**Proof.** The pool books (`RelOn`) without any token or ether invariant, carried to where the call
starts: from the fresh manager to where the history ends (`relOn_historyEnd`), across what the
block in progress did so far (`didSoFar_opChain`), into the transaction's own call, whose
preparation keeps the manager's storage (`transactionStart_books`), and along the frames in
progress to the call, none of them the manager's (`callsTried_reached`, `reachedOutside_books`).
The seeds are the call's (`Lp.callSeeds`); the manager's half of the call's hash premise keeps them
apart. At the call's start world the books read a pool of tick spacing zero as uninitialised, so
the position's liquidity is zero (`relOn_zeroSpacing_words`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **The pool books where a call tried in the next transaction starts**, with no frame of the
manager in progress there: over the call's seeds, from the history's forks, the manager fresh, and
the manager's half of the call's hash premise for position `t` at the call's start. No token or
ether invariant is asked. -/
theorem relOn_at_callTried {hist : History} {freshAt : Nat} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {c : CallTried} {t : U256} (forks : UnderManagerForks hist) (fresh : FreshAtBlockEnd hist freshAt)
    (posmCode : landing.state.getCode Posm.addr = Posm.code)
    (triedIn : TriedInNext landing tx admitted execution c) (ranCode : c.made.call.ranCode = true)
    (outside : NoFrameInProgress manager c)
    (apart : ManagerSlotsApart hist c.made.call.start t (callHashed landing c)) :
    (∃ G, RelOn (Lp.callSeeds landing c c.made.call.start t) c.made.call.start G) ∧
      ∀ pre ∈ (Lp.position c.made.call.start t).readPre,
        pre ∈ Lp.callSeeds landing c c.made.call.start t := by
  obtain ⟨admits, isRun, member⟩ := triedIn
  let W := c.made.call.start
  let S₀ := managerHashed hist ++ hashedBy manager (callHashed landing c)
  let listed := Lp.positionWords W t
  have seedsEq : Lp.callSeeds landing c W t = S₀ ++ listed := rfl
  -- The seeds, apart.
  have all : SlotsApart plainSlots (S₀ ++ listed ++ constantPres) := by
    unfold ManagerSlotsApart ManagerSlotsApartState managerPositionWords AccountSlotsApart at apart
    have list : S₀ ++ listed ++ constantPres =
        (hist.runs.flatMap fun r => hashedBy manager (blockDid r)) ++
          hashedBy manager (callHashed landing c) ++ (Lp.positionWords W t ++ constantPres) := by
      change managerHashed hist ++ hashedBy manager (callHashed landing c) ++ Lp.positionWords W t ++
        constantPres = _
      rw [managerHashed_eq, List.append_assoc]
    rw [list]
    exact apart
  have preApart : PreApart (S₀ ++ listed ++ constantPres) :=
    SlotsApart.preApart hist all fun x member => List.mem_append_right _ member
  -- The position's reads are among the seeds.
  have listedOnly : ∀ pre ∈ (Lp.position W t).readPre, pre ∈ listed := by
    intro pre member
    exact List.mem_append_left _ (List.mem_append_left _ member)
  have listedPos : ∀ pre ∈ (Lp.position W t).readPre, pre ∈ S₀ ++ listed :=
    fun pre member => List.mem_append_right _ (listedOnly pre member)
  refine ⟨?_, listedPos⟩
  -- The books where the history ends.
  let L := hashedBy manager (callHashed landing c) ++ listed
  have separated : NoSlotCollision hist L.toFinset := by
    refine all.mono fun x member => ?_
    rcases List.mem_append.mp member with member | inConst
    · rcases List.mem_append.mp member with inHist | inL
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ inHist))
      · rcases List.mem_append.mp (List.mem_toFinset.mp (Finset.mem_toList.mp inL)) with inRun | inListed
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ inRun))
        · exact List.mem_append_left _ (List.mem_append_right _ inListed)
    · exact List.mem_append_right _ inConst
  obtain ⟨code, G₀, books₀⟩ := relOn_historyEnd forks separated fresh
  have books : RelOn (S₀ ++ listed) (stateWorld hist.now.state) G₀ := by
    rw [show S₀ ++ listed = managerHashed hist ++ L from List.append_assoc _ _ _]
    exact books₀
  -- Across the block so far.
  have soFar : HashedAmong S₀ (didSoFar landing) := by
    refine hashedAmong_of_hashedIn fun x member => List.mem_append_right _ ?_
    obtain ⟨item, seen, hashed⟩ := List.mem_filterMap.mp member
    refine List.mem_filterMap.mpr ⟨item, ?_, hashed⟩
    unfold callHashed
    exact mem_everywhere_append.mpr (.inl (mem_everywhere_append.mpr (.inl seen)))
  have idListed : (Lp.poolKey W t).idPre ∈ listed :=
    listedOnly _ List.mem_cons_self
  obtain ⟨⟨landingCode, G₁, booksLanding⟩, -⟩ :=
    didSoFar_opChain landing (Lp.landing_rootsOK landing) preApart soFar code books idListed
  -- Into the transaction's own call.
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  have rootFacts := execution_rootFacts forks fresh admits isRun
  obtain ⟨prepared, f, ⟨prepares, refund, framed⟩, entered⟩ := isRun
  have same := transactionStart_books noGas ⟨posmCode, landingCode⟩ prepares framed entered
  have rootBooks : RelOn (S₀ ++ listed) execution.running.state.world G₁ :=
    relOn_sload same.2 booksLanding
  -- Along the frames in progress to the call.
  obtain ⟨G, reached, start⟩ : ∃ G : Frame.Run.Node,
      ReachedOutside manager (rootNode execution) c.before G ∧ W = nodeWorldN G := by
    rcases callsTried_reached (a := manager) (P := fun _ => True) (Q := fun _ => False)
        (fun _ _ _ _ _ => trivial) (fun _ _ _ _ q => q) trivial member (.inl ranCode) outside
      with rfl | ⟨G, rc⟩
    · exact ⟨rootNode execution, .here _, rfl⟩
    · exact ⟨G, rc.reached, rc.start⟩
  have hashedBefore : HashedAmong S₀ c.before := by
    intro item seen pre hashed
    cases item with
    | call made inside after => cases hashed
    | step b =>
      refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨Item.step b, ?_, hashed⟩)
      unfold callHashed
      exact mem_everywhere_append.mpr (.inl (mem_everywhere_append.mpr (.inr seen)))
  have counted : CountBooks (S₀ ++ listed)
      (((deltaCount (nodeWorldN (rootNode execution)) : Int) -
        (nonzeroDeltas (S₀ ++ listed) (nodeWorldN (rootNode execution)) : Int)) % 2 ^ 256)
      (nodeWorldN (rootNode execution)) := ⟨rfl, ⟨G₁, rootBooks⟩⟩
  have atCall := reachedOutside_books preApart reached (rootNode execution) rootFacts
    (Blanc.Lift.spine_self_mem _) hashedBefore counted
  rw [seedsEq, show c.made.call.start = nodeWorldN G from start]
  exact atCall.books

/-- **The pool of a position read where a withdrawal call starts has a nonzero tick spacing**: the
position holds liquidity there (`AskFits`), and the pool books there (`relOn_at_callTried`) read a
pool of tick spacing zero as holding none. From the call statements' premises: the history's forks
and both contracts in place (`ReadForCall`), the call tried in the next transaction (`TriedInNext`),
the position as read and no frame of the manager in progress where it starts (`ReadyAt`), and the
manager's half of its hash premise (`CertainInside`). A call whose code did not run is not asked
about: its start world is not reached by a frame. -/
theorem spacing_ne_zero_at_call {hist : History} {freshAt posmFreshAt : Nat} {held : Holding}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {c : CallTried} (readFor : ReadForCall hist freshAt posmFreshAt held)
    (triedIn : TriedInNext landing tx admitted execution c) (ranCode : c.made.call.ranCode = true)
    (ready : ReadyAt c held (sentBy c.made.call)) (holds : 0 < held.liquidity)
    (apart : ManagerSlotsApart hist c.made.call.start held.t (callHashed landing c)) :
    held.pool.tickSpacing.val ≠ 0 := by
  obtain ⟨forks, ⟨fresh, posmFresh⟩, -⟩ := readFor
  obtain ⟨heldAs, -, -, -, outside⟩ := ready
  obtain ⟨⟨G, related⟩, listed⟩ := relOn_at_callTried forks fresh
    (posmLanding_rootCode forks posmFresh landing).1 triedIn ranCode outside apart
  intro zero
  have key : (Lp.position c.made.call.start held.t).key.tickSpacing.val = 0 := by
    change (Lp.poolKeyAt c.made.call.start.state held.t).tickSpacing.val = 0
    rw [heldAs.2.2.1]
    exact zero
  have none := (relOn_zeroSpacing_words related key listed).2
  have liquidity : Lp.liquidity c.made.call.start held.t = held.liquidity := heldAs.2.2.2.1
  unfold Lp.liquidity at liquidity
  omega

end Blanc.V4.Proof

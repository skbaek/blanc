import Blanc.Composition.Uniswap.V4.Proof.ZeroSpacingNoLiquidity
import Blanc.Composition.Uniswap.V4.Proof.AsAskedSuccess
import Blanc.Composition.Uniswap.V4.Proof.IsolationLockerCarry
import Blanc.Composition.Uniswap.V4.Proof.IntegritySpanRequestCarry
import Blanc.Lift.UniswapV4.PoolManager.ManagerOps

/-!
# No liquidity under a pool of tick spacing zero, at every kept call inside a block

Goal `blanc-uniswap-line-v1`, brief `v4-mac-zerospacing2-20261212`. The in-block counterpart of
`NoLiquidityAtZeroSpacing` (`Proof/ZeroSpacingNoLiquidity.lean`, block ends and root boundaries):
in every block after the one where the manager is fresh, at the start and at the return of every
kept call that ran code, or that went to the manager and succeeded, a position whose pool has tick
spacing zero holds no liquidity and its pool's price is zero. The mint carry's form
(`NestedZeroSpacing`, copied verbatim from `Proof/MintCarryWalks.lean`) follows in a line.

**Proof.** No new walk: route (b) of the brief, the existing pool-book carry threaded through the
call tree. `retainedFrame_poolBooks` (`FeeAccrualCallBooks.lean`) carries the related books
(`RelOn`) from a retained frame's entry to its exit. Inside a frame, the books are related at every
node of the spine of a frame not run as the manager (`poolBooks_nonManagerSpine`), and at every
node of a manager frame's spine that ran a child (`RelatedSegments.ranBooks`: such a node ends a
segment). A call that finished at its entry and was sent by a manager frame is not to the manager:
the manager sends only `CALL` and `STATICCALL` (J9, `spine_ops`), whose code address is the
recipient, and the manager's address is no precompile (`enter_done_small`, `manager_big`). The
induction over the call tree (`retainedFrame_callBooks`) has the shape of
`retainedFrame_positionTicksLive`; `relOn_zeroSpacing_words` reads the words off the books.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager (mem_spine_trans)

/-- **The calls whose boundaries the carry relates**: a call that ran code, or a successful call to
the manager. -/
def CallRelated (made : Call) : Prop :=
  made.ranCode = true ∨ (made.message.context.recipient = manager ∧ succeeded made.result = true)

/-- **Books at a call's boundaries**: for a related call (`CallRelated`), the manager's words are
related to a pool ghost where it starts and where its caller resumes. -/
def CallBooks (S : List Bytes) : Item → Prop
  | .step _ => True
  | .call made _ after => CallRelated made → (∃ G, RelOn S made.start G) ∧ ∃ G, RelOn S after G

/-- A finished manager frame sends only `CALL` and `STATICCALL` (J9, `spine_ops`). -/
private theorem managerFrame_spineOps {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) :
    ∀ w ∈ Frame.Run.spine F.run,
      NodeOpsP (· ∈ [MessageOp.call, .staticcall]) (· ≠ HaltOp.selfdestruct) w := by
  rcases F with ⟨r, out, t⟩
  rcases out with fault | ⟨output, st⟩ | ⟨output, st⟩ | ⟨reason, st⟩
  · cases finished
  · refine Blanc.Lift.UniswapV4.PoolManager.spine_ops
      (frame.code.trans Blanc.Lift.UniswapV4.PoolManager.code_eq_managerCode.symm) frame.entered.pc ?_ t
    trivial
  · cases finished
  · cases finished

/-- **A manager frame sends no successful call to the manager that finishes at its entry.** -/
private theorem managerFrame_done_not_manager {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) {r : Frame.Running} {out : Except Fault Frame.Exit}
    {run : Frame.Run r (.exit out)} (member : (⟨r, out, run⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run)
    {f : Frame} {pending : Pending} {pc : Nat} {result : Except Fault Frame.Result}
    (stepped : step r = .ok (.spawn f pending pc)) (entered : enter f = .done result)
    (toManager : f.message.context.recipient = manager) (ok : succeeded result = true) : False := by
  obtain ⟨res, rfl⟩ : ∃ res, result = .ok res := by
    cases result with
    | error e => cases ok
    | ok res => exact ⟨res, rfl⟩
  have ctx : r.context = F.start.context := spine_context F.run _ member
  have noGas : r.context.block.rules.stateGas = none := by rw [ctx]; exact frame.noStateGas
  obtain ⟨op, hop, ho⟩ := spawn_opcode stepped
  have allowed := (managerFrame_spineOps frame finished _ member).1 op hop
  have route : f.message.disablePrecompiles = false →
      f.message.codeAddress = some f.message.context.recipient := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
    rcases allowed with rfl | rfl
    · exact call_spawn_codeAddress noGas ho
    · exact staticcall_spawn_codeAddress noGas ho
  have small := enter_done_small route entered
  rw [toManager] at small
  exact absurd small (by have := manager_big; omega)

open private frame_resumeBooks poolBooks_nonManagerSpine FrameEntryFacts.sized
  FrameEntryFacts.spineHasCode from Blanc.Uniswap.V4.Proof.FeeAccrualCallBooks

/-- **Books at every related call of a retained frame.** For a frame of a block of a history,
with the related books at its entry: every related call that the frame or a kept descendant made
has related books where it starts and where its caller resumes. -/
theorem retainedFrame_callBooks {hist : History} {block : Block.Run hist.cfg} (inHistory : block ∈ hist.runs)
    {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset) :
    ∀ F : Frame.Run.Node, FrameEntryFacts F → Frame.rawFinished F.exit = true →
      (∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block)) →
      ∀ G, RelOn (managerHashed hist ++ listed) F.start.state.world G →
      ∀ item ∈ everywhere (did F.run), CallBooks (managerHashed hist ++ listed) item := by
  let S := managerHashed hist ++ listed
  intro F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
    intro facts finished retained G initial
    have resumeBooks := frame_resumeBooks facts retained
      (fun c _ entry finished seen G related =>
        retainedFrame_poolBooks inHistory separated c entry finished seen G related)
    -- Books at every ran call of the spine; at every node if the frame is not the manager's.
    have atSpine :
        (F.start.context.recipient ≠ manager → ∀ v ∈ Frame.Run.spine F.run, ∃ G, RelOn S (nodeWorldN v) G) ∧
        ∀ v ∈ Frame.Run.spine F.run, IsRanCall v = true → ∃ G, RelOn S (nodeWorldN v) G := by
      by_cases recipient : F.start.context.recipient = manager
      · have frame : ManagerFrame F :=
          ⟨beq_iff_eq.mpr recipient, facts.executes recipient, facts.entered, facts.noStateGas⟩
        obtain ⟨last, _, _, _, _, _, walk⟩ := retainedManager_spineWalk inHistory separated facts
          frame finished (FrameEntryFacts.sized facts) retained resumeBooks initial
        exact ⟨fun other => (other recipient).elim, fun v member ran => walk.ranBooks member ran⟩
      · have books := poolBooks_nonManagerSpine facts recipient resumeBooks initial
        have every : ∀ v ∈ Frame.Run.spine F.run, ∃ G, RelOn S (nodeWorldN v) G :=
          fun v member => by obtain ⟨G', related, _⟩ := books v member; exact ⟨G', related⟩
        exact ⟨fun _ => every, fun v member _ => every v member⟩
    intro item seen
    rw [everywhere_did_eq_spine] at seen
    obtain ⟨v, member, atNode⟩ := List.mem_flatMap.mp seen
    have code := FrameEntryFacts.spineHasCode facts member
    rcases v with ⟨r, out, run⟩
    cases run with
    | halt | next | callDoneEnd | callRanEnd =>
      simp only [nodeItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero,
        everywhere, List.mem_singleton] at atNode
      subst item
      trivial
    | @callDone _ f pending pc result state _ stepped entered returned rest =>
      let v : Frame.Run.Node := ⟨r, out, .callDone stepped entered returned rest⟩
      have head : v.head = .callDone f result pc state := rfl
      simp only [nodeItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero,
        everywhere, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at atNode
      rcases atNode with rfl | rfl
      · trivial
      · intro related
        rcases related with ran | ⟨toManager, ok⟩
        · cases ran
        by_cases recipient : F.start.context.recipient = manager
        · have frame : ManagerFrame F :=
            ⟨beq_iff_eq.mpr recipient, facts.executes recipient, facts.entered, facts.noStateGas⟩
          exact (managerFrame_done_not_manager frame finished member stepped entered toManager ok).elim
        · have every := atSpine.1 recipient
          obtain ⟨GV, booksV⟩ := every _ member
          have resumes : v.parentNext = some ⟨_, out, rest⟩ := rfl
          have nextMember : (⟨_, out, rest⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run :=
            mem_spine_trans member (by
              rw [spine_of_parentNext_some resumes]
              exact List.mem_cons_of_mem _ (spine_self_mem _))
          obtain ⟨GU, booksU⟩ := every _ nextMember
          have started : RelOn S f.enteredWorld GV :=
            relOn_sload (callDone_entry_words (a := manager) head) booksV
          have resumed : RelOn S state.world GU := booksU
          exact ⟨⟨GV, started⟩, ⟨GU, resumed⟩⟩
    | @callRan _ f pending pc cr raw state _ stepped entered child returned rest =>
      let v : Frame.Run.Node := ⟨r, out, .callRan stepped entered child returned rest⟩
      let c : Frame.Run.Node := ⟨cr, raw, child⟩
      have head : v.head = .callRan f cr raw pc state := rfl
      have entryWords := (callRan_entry_words (a := manager) head code).1
      obtain ⟨GV, booksV⟩ := atSpine.2 v member rfl
      simp only [nodeItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero,
        everywhere, List.append_nil, List.mem_cons] at atNode
      rcases atNode with rfl | rfl | childItem
      · trivial
      · intro _
        obtain ⟨GU, booksU, _⟩ := resumeBooks v member ⟨_, out, rest⟩ rfl rfl GV booksV
        exact ⟨⟨GV, relOn_sload entryWords booksV⟩, ⟨GU, booksU⟩⟩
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
          exact ih c smaller (facts.childAt member child stepped entered)
            (Frame.finished_of_settlementCommits ok) childRetained GV (relOn_sload entryWords booksV) item childItem
        · rw [ite_eq_right ok, everywhere] at childItem
          exact (List.not_mem_nil childItem).elim

/-- **Books at every related call of a block after the fresh one**: under the manager's forks,
with the manager fresh at the end of block `k`, every related call among what a later block did
and kept has related books where it starts and where its caller resumes. -/
theorem callBooks_fromFresh {hist : History} (forks : UnderManagerForks hist) {listed : List Bytes}
    (separated : NoSlotCollision hist listed.toFinset) {k : Nat} (fresh : FreshAtBlockEnd hist k) :
    ∀ n (nIn : n < hist.runs.length), k < n →
      ∀ item ∈ everywhere (blockDid hist.runs[n]), CallBooks (managerHashed hist ++ listed) item := by
  intro n nIn later item inBlock
  have blockMem : hist.runs[n] ∈ hist.runs := List.getElem_mem _
  obtain ⟨root, inBody, inRoot⟩ := mem_everywhere_blockDid.mp inBlock
  have code := (managerCodeFromFresh forks fresh n nIn (Nat.le_of_lt later)).2 later root inBody
  have books := (poolBooks_fromFresh forks separated fresh n nIn (Nat.le_of_lt later)).2 later root inBody
  simp only [executionDid, everywhere, List.append_nil, List.mem_cons] at inRoot
  rcases inRoot with rfl | inside
  · exact fun _ => books
  · by_cases ok : succeeded root.settled = true
    · rw [ite_eq_left ok] at inside
      obtain ⟨G, initial⟩ := books.1
      exact retainedFrame_callBooks blockMem separated
        ⟨root.running, root.outcome, root.run⟩ (FrameEntryFacts.ofRoot blockMem inBody code)
        (Frame.finished_of_settlementCommits ok) (everywhere_of_keptRoot inBody ok) G initial item inside
    · rw [ite_eq_right ok, everywhere] at inside
      exact (List.not_mem_nil inside).elim

end Blanc.V4.Headline

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **No liquidity under a pool of tick spacing zero at every related call of a later block**: for
every position whose pool has tick spacing zero and whose reads the manager's hash premise covers,
in every block after `start`, at the start and at the return of every kept call that ran code or
went to the manager and succeeded, the pool's price is zero and the position holds no liquidity. -/
def CallsZeroSpacing (hist : History) (start : Nat) : Prop :=
  ∀ p : Pos, p.key.tickSpacing.val = 0 → NoSlotCollision hist p.readPre.toFinset →
    ∀ blk ∈ hist.runs.drop (start + 1), ∀ (made : Call) (inside : List Item) (after : World),
      Item.call made inside after ∈ everywhere (blockDid blk) → CallRelated made →
        (sqrtPrice made.start p.key = 0 ∧ positionLiquidity made.start p = 0) ∧
          (sqrtPrice after p.key = 0 ∧ positionLiquidity after p = 0)

/-- **From the fresh manager, at every related call of a later block.** -/
theorem callsZeroSpacing_of_fresh {hist : History} (forks : UnderManagerForks hist) {k : Nat}
    (fresh : FreshAtBlockEnd hist k) : CallsZeroSpacing hist k := by
  intro p zero apart blk member made inside after seen related
  obtain ⟨n, nIn, later, rfl⟩ := exists_getElem_of_mem_drop member
  have books := callBooks_fromFresh forks apart fresh n nIn (by omega) _ seen related
  obtain ⟨⟨G, atStart⟩, ⟨G', atAfter⟩⟩ := books
  have listed : ∀ b ∈ p.readPre, b ∈ managerHashed hist ++ p.readPre :=
    fun _ hb => List.mem_append_right _ hb
  exact ⟨relOn_zeroSpacing_words atStart zero listed, relOn_zeroSpacing_words atAfter zero listed⟩

/-- **At every related call, under the additions headline's premises**: from block `freshAt` on. -/
theorem callsZeroSpacing {hist : History} (forks : UnderManagerForks hist)
    {freshAt posmFreshAt readAt : Nat} (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt) :
    CallsZeroSpacing hist freshAt :=
  callsZeroSpacing_of_fresh forks placed.1.1

/-- A later start keeps the fact. -/
theorem CallsZeroSpacing.mono {hist : History} {a b : Nat} (h : CallsZeroSpacing hist a)
    (le : a ≤ b) : CallsZeroSpacing hist b := by
  intro p zero apart blk member
  obtain ⟨j, hj, later, rfl⟩ := exists_getElem_of_mem_drop member
  exact h p zero apart _ (getElem_mem_drop hj (by omega))

/-- **The mint carry's form** (copied verbatim from `Proof/MintCarryWalks.lean`, brief
`v4-mac-mintcarry3-20261212`; the master reconciles the duplicate at merge): in every block after
`start`, inside a kept request shell, where a kept `modifyLiquidity` call to the manager returns, a
position whose pool has tick spacing zero and whose reads the manager's hash premise covers holds
no liquidity. The consumer is obligation (a) of the mint carry, with
`start = max freshAt posmFreshAt`. It is the in-request counterpart of `NoLiquidityAtZeroSpacing`
(block ends). The call's sender is not restricted. -/
def NestedZeroSpacing (hist : History) (start : Nat) : Prop :=
  ∀ blk ∈ hist.runs.drop (start + 1), ∀ (made : Call) (inside : List Item) (after : World),
    Item.call made inside after ∈ everywhere (blockDid blk) → ShellCall made.message.context →
    succeeded made.result = true →
    ∀ (m : Call) (mInside : List Item) (mAfter : World), Item.call m mInside mAfter ∈ everywhere inside →
    succeeded m.result = true → m.message.context.recipient = manager →
    calldataSelector m.message.context.calldata = selModifyLiquidity →
    ∀ p : Pos, p.key.tickSpacing.val = 0 → NoSlotCollision hist p.readPre.toFinset →
      positionLiquidity mAfter p = 0

/-- `CallsZeroSpacing` gives the mint carry's form: a call listed inside a listed call is listed
(`everywhere_inside`), and a successful call to the manager is related. -/
theorem CallsZeroSpacing.nested {hist : History} {start : Nat} (h : CallsZeroSpacing hist start) :
    NestedZeroSpacing hist start :=
  fun blk member _ _ _ seen _ _ m _ _ inner ok toManager _ p zero apart =>
    (h p zero apart blk member m _ _ (everywhere_inside _ seen _ inner) (.inr ⟨toManager, ok⟩)).2.2

/-- **The mint carry's form, in the shape it takes**: under the manager's forks with both
contracts in place, from block `max freshAt posmFreshAt` on. -/
theorem nestedZeroSpacing : ∀ (hist : History) (freshAt posmFreshAt readAt : Nat),
    UnderManagerForks hist → ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    NestedZeroSpacing hist (max freshAt posmFreshAt) :=
  fun _ _ _ _ forks placed => ((callsZeroSpacing forks placed).mono (Nat.le_max_left _ _)).nested

end Blanc.V4.Proof

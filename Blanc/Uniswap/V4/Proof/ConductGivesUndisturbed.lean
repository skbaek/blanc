import Blanc.Uniswap.V4.Proof.ConductGivesKept
import Blanc.Uniswap.V4.Proof.OpsOfMem
import Blanc.Uniswap.V4.Proof.FeesAccrueUndisturbed

/-!
# The one conduct premise gives the summed fee statement's (`v4_conduct_gives_undisturbed`)

Goal `blanc-uniswap-line-v1`, section 8 ("The chain connects"): `v4_conduct_gives_undisturbed`
(`Headline/Conduct.lean`), from the carry over the owner's side's calls
(`Proof/IntegrityBlockCarryConduct.lean`, `integrityCarryW`) that `v4_conduct_gives_kept_proved`
runs.

A liquidity call on the position as the position manager's books name it (`Lp.position`) is a
`modifyLiquidity` the position manager sends the manager with the position's number as salt. The
carry examines every successful frame the position manager enters the manager with, and admits it
only with a salt other than the position's (`CarryFrmW.notLiquidity`, which is where the owner's
side's conduct and W2 are spent). So:

* **The salt carry** (`saltCarry`): `integrityCarryW`, observing at each call that, if it is a
  successful `modifyLiquidity` the position manager sent the manager and that ran code, its salt is
  not `t` (`NoSaltCall`). The observation of a call that ran code is the admitted child's
  `notLiquidity`.
* **Over a recorded block** (`saltRootRule`, `blockSaltCarry`), as `keptRootRule` and
  `blockKeptCarry` run the kept carry.
* **The moments** (`op_mem_opsIn_of_blockEndPlace_le`): a moment at or after the end of block
  `readAt` that is an operation is an operation of a block after `readAt`; with `mem_opsIn` it is a
  call of what that block did.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## 1. The salt carry -/

/-- **What the salt carry observes of a call**: if the manager ran it as a successful
`modifyLiquidity` sent by the position manager, its salt (the call's ninth word) is not `t`. -/
def NoSaltCall (t : U256) : Item → Prop
  | .call made _ _ => RunsAs manager made.message.context = true → made.ranCode = true →
      succeeded made.result = true → made.message.context.caller = Posm.addr →
      calldataSelector made.message.context.calldata = selModifyLiquidity →
      calldataWord made.message.context.calldata 8 ≠ t.toNat
  | .step _ => True

/-- **The salt carry**: `integrityCarryW`, observing `NoSaltCall` at each call. A call that ran no
code is not observed; one that ran code and succeeded has its child admitted (`descend`), whose
`notLiquidity` is the observation. -/
theorem saltCarry {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
    (h : CarryHypsW hist run read t L) :
    SpineCarry (CarryFrmW hist run read t L) (fun _ => False) (IntegrityInvIn hist run read t)
      (NoSaltCall t) where
  instruction := fun _ _ _ => trivial
  next := (integrityCarryW h).next
  halt := (integrityCarryW h).halt
  callDone := by
    intro F i c frm upTo
    refine ⟨((integrityCarryW h).callDone c frm upTo).1, ?_⟩
    unfold DoneAt.item
    intro _ ran
    cases ran
  enter := (integrityCarryW h).enter
  rollback := (integrityCarryW h).rollback
  jumped := fun _ _ jump => jump.elim
  descend := (integrityCarryW h).descend
  returned := (integrityCarryW h).returned
  callSeen := by
    intro F i c frm upTo _ _
    unfold RanAt.item
    intro toManager _ kept sender sel
    have ctx : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
    have recipient : c.childNode.start.context.recipient = manager := by
      change c.cr.context.recipient = manager
      rw [ctx]
      exact beq_iff_eq.mp toManager
    have senderC : senderOf c.childNode = Posm.addr := by
      change c.cr.context.caller = Posm.addr
      rw [ctx]
      exact sender
    have selC : entrySelector c.childNode = selModifyLiquidity := by
      change calldataSelector c.cr.context.calldata = selModifyLiquidity
      rw [ctx]
      exact sel
    have word := (frm.descend h c upTo kept).notLiquidity recipient senderC selC
    change calldataWord c.cr.context.calldata 8 ≠ t.toNat at word
    rw [ctx] at word
    exact word

/-! ## 2. Over a recorded block -/

/-- **The salt carry over a recorded root**: as `keptRootRule`; the root's own call is sent by
neither contract, so its observation holds. -/
theorem saltRootRule {hist : History} {run : List Item} {read : World} {t : U256}
    {block : Block.Run hist.cfg} (inHistory : block ∈ hist.runs)
    (h : CarryHypsW hist run read t (blockDid block)) :
    RootRule block (IntegrityInvIn hist run read t)
      fun root => ∀ x ∈ everywhere [executionDid root], NoSaltCall t x := by
  intro root inBlock codeP codeM entry notP notM atCheckpoint
  obtain ⟨atEntry, settles⟩ := root_books codeP codeM entry
  have ctx : root.running.context = root.frame.message.context := (Frame.enterWith_run entry).2.1
  have sender : senderOf (rootNode root) = root.frame.message.context.caller := by
    change root.running.context.caller = _
    rw [ctx]
  have frmOf : succeeded root.settled = true →
      CarryFrmW hist run read t (blockDid block) (rootNode root) := fun kept =>
    { scope := ScopeFrame.ofRoot inHistory inBlock codeP codeM kept
      finished := root_finished kept
      own := ⟨⟨none, root.frame.message, true, root.running.state.world, root.settled⟩, did root.run,
        settledWorld root, root_mem_blockDid inBlock kept, ctx.symm, kept⟩
      notMulticall := fun _ isManager => absurd (sender.symm.trans isManager) notM
      callback := fun _ _ isManager => absurd (sender.symm.trans isManager) notM
      unlockLock := fun _ _ isPosm => absurd (sender.symm.trans isPosm) notP
      notLiquidity := fun _ isPosm _ => absurd (sender.symm.trans isPosm) notP }
  refine (saltCarry h).rootKept root frmOf atCheckpoint (fun inv => inv.of_sameBooks atEntry)
    (fun kept exits => by
      obtain ⟨e, out, same⟩ := settles kept
      exact (exits e out).of_sameBooks same)
    (fun _ _ => ?_)
  unfold executionDid
  intro _ _ _ fromPosm
  exact absurd fromPosm notP

/-- **The salt carry over one block**: with the premises of `blockKeptCarry`, every call of block
`n + 1` is observed (`NoSaltCall`). -/
theorem blockSaltCarry (rules : PosmFrameRules) (hist : History) (run : List Item)
    (freshAt posmFreshAt readAt : Nat) (t : U256) (read : World) (n : Nat)
    (inHist : n + 1 < hist.runs.length) (forks : UnderManagerForks hist)
    (inPlace : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    (exists_ : ExistsAtBlockEnd hist readAt t read)
    (runs : ∀ blk ∈ hist.runs.drop (posmFreshAt + 1), PosmCodeRunsIn (blockDid blk))
    (callsBack : ∀ blk ∈ hist.runs.drop (freshAt + 1), ManagerCallsBackToUnlocker (blockDid blk))
    (forwards : ∀ blk ∈ hist.runs.drop (freshAt + 1), ManagerForwardsTo (blockDid blk))
    (keyFiled : KeyFiled read t) (slotsApart : WithdrawalSlotsApart hist read t (Lp.owner read t) run)
    (readLe : readAt ≤ n) (quiet : OwnersSideSendsNothing read t (blockDid hist.runs[n + 1]))
    (noZero : NoCallFromZero (blockDid hist.runs[n + 1]))
    (callers : CallersSlotsApartIn hist read t run (blockDid hist.runs[n + 1]))
    (before : IntegrityInvIn hist run read t
      (stateWorld (hist.runs[n]'(Nat.lt_of_succ_lt inHist)).post.state)) :
    ∀ x ∈ everywhere (blockDid hist.runs[n + 1]), NoSaltCall t x := by
  have inHistory : hist.runs[n + 1] ∈ hist.runs := List.getElem_mem _
  have persists : ∀ r ∈ hist.runs, CodePersistsFork r.fork :=
    fun r member => codePersistsFork_of_mem (forks r member)
  obtain ⟨⟨⟨freshIn, freshM⟩, ⟨posmIn, freshP⟩⟩, freshLe, posmLe⟩ := inPlace
  have codesN : CodesAt (hist.runs[n]'(Nat.lt_of_succ_lt inHist)).post.state :=
    ⟨(isHistory_code_cancun hist.isHistory persists Posm.code_size_ne Posm.code_not_designator
        posmFreshAt posmIn freshP.1).1 n _ (by omega),
      (isHistory_code_cancun hist.isHistory persists managerCode_size_ne Owed.managerCode_not_designator
        freshAt freshIn freshM.1).1 n _ (by omega)⟩
  have parent := consecutive_block_boundary hist.isHistory n inHist
  rw [parent] at codesN before
  have filedHyps : FiledHyps hist run read t (blockDid hist.runs[n + 1]) :=
    ⟨rules, runs _ (getElem_mem_drop inHist (by omega)), keyFiled, slotsApart.2,
      posmApart_of_block inHistory⟩
  have carryHyps : CarryHypsW hist run read t (blockDid hist.runs[n + 1]) :=
    { filedHyps with
      exists_ := exists_.2.1
      w1 := posm_token_entries_name
      w2 := posm_requests_name
      unlockEntry := posmUnlockEntry
      unlockForwards := posmUnlockForwards
      conduct := quiet
      noZero := noZero
      callers := callers
      callsBack := callsBack _ (getElem_mem_drop inHist (by omega))
      forwards := forwards _ (getElem_mem_drop inHist (by omega))
      managerApart := managerApart_of_block inHistory (WithdrawalSlotsApart.nil slotsApart).1 }
  obtain ⟨-, roots⟩ := block_books (persists _ inHistory) (integrityInv_respect hist run read t)
    (saltRootRule inHistory carryHyps) ⟨codesN, before⟩
  exact seen_blockDid roots

/-! ## 3. The moments after a block's end -/

/-- **An operation at or after the end of block `m`, among the moments of a pool, is an operation
of a block after `m`.** The moment at the end of block `m` is that block end itself. -/
theorem op_mem_opsIn_of_blockEndPlace_le (hist : History) (key : PoolKey) (freshAt m : Nat)
    (le : freshAt ≤ m) (inHist : m < hist.runs.length) {between : Nat} {op : PoolOp}
    (at_ : (momentsOnPool hist key freshAt)[between]? = some (.op op))
    (after : blockEndPlace hist key freshAt m ≤ between) :
    ∃ blk ∈ hist.runs.drop (m + 1), op ∈ opsIn blk key := by
  rcases Nat.eq_or_lt_of_le after with same | later
  · rw [← same, momentsOnPool_blockEndPlace hist key freshAt m le inHist] at at_
    cases at_
  have freshIn : freshAt < hist.runs.length := by omega
  let g : Block.Run hist.cfg → List Moment := fun block =>
    (opsIn block key).map .op ++ [.blockEnd (stateWorld block.post.state)]
  let D := hist.runs.drop (freshAt + 1)
  have split : momentsOnPool hist key freshAt =
      ([Moment.blockEnd (stateWorld hist.runs[freshAt].post.state)] ++
        (D.take (m - freshAt)).flatMap g) ++ (D.drop (m - freshAt)).flatMap g := by
    unfold momentsOnPool
    rw [List.getElem?_eq_getElem freshIn, List.append_assoc, ← List.flatMap_append,
      List.take_append_drop]
    rfl
  have len : ([Moment.blockEnd (stateWorld hist.runs[freshAt].post.state)] ++
      (D.take (m - freshAt)).flatMap g).length = blockEndPlace hist key freshAt m + 1 := by
    unfold blockEndPlace
    rw [List.length_append, List.length_singleton, List.length_flatMap, Nat.add_comm]
    congr 2
    apply List.map_congr_left
    intro block _
    rw [List.length_append, List.length_map, List.length_singleton]
  rw [split, List.getElem?_append_right (by omega)] at at_
  obtain ⟨blk, member, inBlock⟩ := List.mem_flatMap.mp (List.mem_of_getElem? at_)
  refine ⟨blk, ?_, ?_⟩
  · rw [List.drop_drop] at member
    rwa [show freshAt + 1 + (m - freshAt) = m + 1 by omega] at member
  · rcases List.mem_append.mp inBlock with ops | closing
    · obtain ⟨op', mem, eq⟩ := List.mem_map.mp ops
      cases eq
      exact mem
    · rw [List.mem_singleton] at closing
      cases closing

end Blanc.V4.Proof

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof

/-- **The one conduct premise gives the summed fee statement's** (`v4_conduct_gives_undisturbed`).
As in `v4_conduct_gives_kept_proved`, the kept carry takes the invariant from block to block after
the reading; over each such block the salt carry observes that no successful `modifyLiquidity` the
position manager sends the manager has the position's number as salt. A moment from the end of
block `readAt` on that is an operation is a call of a block after it (`mem_opsIn`), and a liquidity
call on `Lp.position read t` is such a call with that salt. -/
theorem v4_conduct_gives_undisturbed_proved : v4_conduct_gives_undisturbed := by
  intro hist freshAt posmFreshAt readAt t read forks placed existing quiet noZero slots callers
  have runs := codeStaysStatement posmDelegatesToSelf hist freshAt posmFreshAt readAt forks placed
    (posmCodeHeldStatement hist freshAt posmFreshAt readAt forks placed)
  have callsBack := managerCallbackStatement hist freshAt posmFreshAt readAt forks placed
  have forwards := managerForwards hist freshAt posmFreshAt readAt forks placed
  have filed : KeyFiled read t := keyFiled_of_poolKey rfl existing.2.2
  obtain ⟨readIn, readEq⟩ := existing.1
  have all : ∀ later : Nat, readAt ≤ later → ∀ inHist : later < hist.runs.length,
      IntegrityInvIn hist [] read t (stateWorld hist.runs[later].post.state) := by
    intro later le
    induction later, le using Nat.le_induction with
    | base =>
      intro inHist
      have atRead : stateWorld (hist.runs[readAt]'inHist).post.state = read := readEq.symm
      rw [atRead]
      exact integrityInv_read hist read t
    | succ n le ih =>
      intro inHist
      have member : hist.runs[n + 1] ∈ hist.runs.drop (readAt + 1) :=
        getElem_mem_drop inHist (Nat.succ_le_succ le)
      exact (blockKeptCarry posmFrameRules hist [] freshAt posmFreshAt readAt t read n inHist forks
        placed existing runs callsBack forwards filed slots le (quiet _ member) (noZero _ member)
        (callers _ member) (ih (Nat.lt_of_succ_lt inHist))).1
  have salted : ∀ blk ∈ hist.runs.drop (readAt + 1), ∀ x ∈ everywhere (blockDid blk), NoSaltCall t x := by
    intro blk member
    obtain ⟨j, inHist, le, rfl⟩ := exists_getElem_of_mem_drop member
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    exact blockSaltCarry posmFrameRules hist [] freshAt posmFreshAt readAt t read n inHist forks placed
      existing runs callsBack forwards filed slots (by omega) (quiet _ member) (noZero _ member)
      (callers _ member) (all n (by omega) (Nat.lt_of_succ_lt inHist))
  intro position moments place count between op le _ at_ liquidityCall
  obtain ⟨blk, member, opIn⟩ :=
    op_mem_opsIn_of_blockEndPlace_le hist position.key freshAt readAt placed.2.1 readIn at_ le
  obtain ⟨item, isOp⟩ := mem_opsIn.mp opIn
  unfold isOpOn at isOp
  obtain ⟨toManager, ran, kept, -, -⟩ := of_decide_eq_true isOp
  obtain ⟨sel, named⟩ := liquidityCall
  have fromPosm : op.call.message.context.caller = Posm.addr := congrArg Pos.owner named
  have salt : Nat.toU256 (calldataWord op.call.message.context.calldata 8) = t := congrArg Pos.salt named
  refine salted blk member _ item toManager ran kept fromPosm sel ?_
  rw [← salt, U256.toNat_toU256_of_lt]
  exact U256.toNat_lt _

end Blanc.V4.Headline

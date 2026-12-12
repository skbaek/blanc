import Blanc.Composition.Uniswap.V4.Proof.IsolationRequest
import Blanc.Composition.Uniswap.V4.Proof.IsolationOwnerCarry

/-!
# The owner word of a request's tokens is kept across its own action frame (WP5, R6)

Goal `blanc-uniswap-line-v1`, WP5 (request isolation), item (c). `requestKeepsOwnerBefore` proves
`RequestKeepsOwnerBefore` from the liquidity round's walk: the request's own action frame makes a
kept `modifyLiquidity` call, so it was entered unlocked (`entered_unlocked_of_modifyCall`); its hops
(the `modifyLiquidities` shell and the manager's `unlock`) store nothing and call only the next hop
(`modify_ownerFrm`); so the owner carry (`ownerCarry`) walks the request from its start and keeps the
owner of the token at every node of the action frame.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

section
variable {L : List Item}

/-- **A kept call of a frame of the owner carry runs a frame of the owner carry, entered with the
record and owner word kept.** -/
theorem ownerChild (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    (apartC : ManagerConstApartIn L) {key : World} {t : U256} (apart : PosmRecordApartIn L key t)
    {s : Address} (nonzero : s ≠ 0) {ref : World} {F : Frame.Run.Node} (frm : OwnerFrm L s F)
    (start : RecordKeptIn key t [tokenSlot t Posm.ownerOfBase] ref F.start.state.world) {k : Nat}
    (d : RanAt F k) (kept : succeeded d.made.result = true) :
    OwnerFrm L s d.childNode ∧
      RecordKeptIn key t [tokenSlot t Posm.ownerOfBase] ref d.childNode.start.state.world := by
  have carry := ownerCarry runs callsBack apartC apart nonzero ref
  have nodes := (carry.frame F frm start).1
  have upTo : SpineUpTo (RecordKeptIn key t [tokenSlot t Posm.ownerOfBase] ref) F k :=
    fun _ _ n hn => nodes n (List.mem_of_getElem? hn)
  have entered := carry.enter d frm upTo
  exact ⟨carry.descend d frm upTo entered kept (fun h => h), entered⟩

/-- **A `modifyLiquidities` request's hops are frames of the owner carry** once the callback frame
is: the request frame `R` stores nothing and calls only `unlock` (`modify_onlySpawn`), and the
manager's `unlock` frame calls only the callback (`unlock_onlySpawn`). -/
theorem modify_ownerFrm (runs : PosmCodeRunsIn L) {R : Frame.Run.Node} (scopeR : ScopeFrame L R)
    (recipientR : R.start.context.recipient = Posm.addr) (entryR : entrySelector R = selModifyLiquidities)
    {i : Nat} (u : RanAt R i) (keptU : succeeded u.made.result = true)
    {acts : List PosmAction} (dataU : u.f.message.context.calldata = unlockRequest acts) {j : Nat}
    (cb : RanAt u.childNode j) {s : Address} (ownA : OwnerFrm L s cb.childNode) :
    OwnerFrm L s R ∧ OwnerFrm L s u.childNode := by
  have frameR := scopeR.posmFrame recipientR
  have first := u.modifyFirstCall scopeR recipientR entryR
  have scopeM := scopeR.child runs u keptU
  have ctxM : u.cr.context = u.f.message.context := Frame.enter_run_context u.entered
  have mgrM : u.childNode.start.context.recipient = manager := by
    change u.cr.context.recipient = _
    rw [ctxM]
    exact first.2.1
  have otherM : u.childNode.start.context.recipient ≠ Posm.addr := by
    rw [mgrM]
    exact CarryFrm.manager_ne_posm
  have finM : Frame.rawFinished u.childNode.exit = true :=
    Frame.finished_of_settlementCommits ((succeeded_bind_settle u.f u.raw).symm.trans keptU)
  have frameM : ManagerFrame u.childNode := scopeM.managerFrame mgrM
  have ownM : OwnerFrm L s u.childNode := by
    refine .own scopeM (fun posm => absurd posm otherM) fun d kept => ?_
    have same := unlock_onlySpawn frameM finM scopeM.facts.frameSized_core
      (by change u.cr.context.calldata = _; rw [ctxM]; exact dataU) cb.node_mem cb.nodeSpawn
      d.node d.node_mem _ d.nodeSpawn
    rw [d.childNode_eq_of_node cb same]
    exact ownA
  refine ⟨.own scopeR (fun _ x hx st => ?_) fun d kept => ?_, ownM⟩
  · have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector entryR (by decide +kernel)
    rw [show selModifyLiquidities.toU256 =
      Blanc.Lift.UniswapV4.PositionManager.CallSites.modifyLiquiditiesSel by decide +kernel] at word
    exact Blanc.Lift.UniswapV4.PositionManager.ModifyStoreFree.modify_noSStore frameR.code
      frameR.entered.pc frameR.entered.stack word x hx st
  · have same := modify_onlySpawn entryR frameR scopeR.facts.frameSized_core u.node_mem u.nodeSpawn
      d.node d.node_mem _ d.nodeSpawn
    rw [d.childNode_eq_of_node u same]
    exact ownM

end

/-- **The owner word of a request's tokens, across its own action frame and where it returns**: the
conclusion of `RequestKeepsOwnerBefore` together with the owner of `t` where the request returns as
where it starts, both from one owner-carry walk of the frame entered at the request's start. -/
private theorem request_owner_core (rounds : LiquidityRoundCalls) :
  ∀ (hist : History) (freshAt posmFreshAt readAt : Nat), UnderManagerForks hist →
    ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    ∀ (entry : Entry) (pay : Payment) (a : PosmAction), pay.Settles → a.code.toNat ≤ 0x01 →
    (actionsRequest entry (pay.before ++ a :: pay.after)).length < 2 ^ 32 →
    ∀ blk ∈ hist.runs.drop (readAt + 1), ∀ (made : Call) (inside : List Item) (after : World),
    Item.call made inside after ∈ everywhere (blockDid blk) → Lp.RunsPosm made.message.context →
    made.message.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after) →
    succeeded made.result = true → sentBy made ≠ 0 →
    ∀ t : U256, PositionSlotsApart hist after t (Lp.owner after t) →
    (∃ A : Frame.Run.Node, ScopeFrame (blockDid blk) A ∧ PosmFrame A ∧
      Frame.rawFinished A.exit = true ∧
      (A.start.context.calldata = actionsRequest .withoutUnlock (pay.before ++ a :: pay.after) ∨
        A.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after)) ∧
      A.start.context.calldata.length < 2 ^ 32 ∧
      ∃ (i : Nat) (c : RanAt A i), c.childNode.start.context.recipient = manager ∧
        calldataSelector c.made.message.context.calldata = selModifyLiquidity ∧
        succeeded c.made.result = true ∧
        liquidityCallsIn (.call made inside after) = [⟨c.made, did c.child, c.state.world⟩] ∧
        (∀ x ∈ Frame.Run.spine A.run, ∀ sx, nodeSpawn x = some sx →
          calldataSelector sx.child.message.context.calldata = selModifyLiquidity → x = c.node) ∧
        ∀ g ∈ Frame.Run.spine A.run, Lp.owner (nodeWorldN g) t = Lp.owner made.start t) ∧
    Lp.owner after t = Lp.owner made.start t := by
  intro hist freshAt posmFreshAt readAt forks placed entry pay a settles low short blk member made inside
    after hm posm request kept nonzero t apartT
  have low2 : a.code.toNat ≤ 0x02 := by omega
  have spares := spares_of_request settles low
  have inHist : blk ∈ hist.runs := List.mem_of_mem_drop member
  obtain ⟨runs, -, reach⟩ := call_reached forks placed member
  have callsBack : ManagerCallsBackToUnlocker (blockDid blk) := by
    refine managerCallbackStatement hist freshAt posmFreshAt readAt forks placed blk ?_
    have split : hist.runs.drop (readAt + 1) = (hist.runs.drop (freshAt + 1)).drop (readAt - freshAt) := by
      rw [List.drop_drop]
      congr 1
      have := placed.2.1
      omega
    rw [split] at member
    exact List.mem_of_mem_drop member
  have apartRec : PosmRecordApartIn (blockDid blk) after t := fun F listed frame =>
    ⟨_, posmApart_of_block inHist F listed frame _ apartT.2⟩
  have apartC : ManagerConstApartIn (blockDid blk) := managerConstApart_of_block inHist apartT.1
  have common : ∀ G, ReachedFrame (blockDid blk) made inside after G →
      G.start.context.recipient = Posm.addr ∧ senderOf G ≠ 0 ∧
      G.start.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after) ∧
      liquidityCallsIn (.call made inside after) = ownLiq G := by
    intro G reached
    refine ⟨by rw [← reached.context]; exact posm.1, by unfold senderOf; rw [← reached.context]; exact nonzero,
      by rw [← reached.context]; exact request, ?_⟩
    rw [liquidityCallsIn_posm posm, reached.insideEq]
    rfl
  have nodesOf : ∀ {s : Address} (nz : s ≠ 0) {A : Frame.Run.Node}, OwnerFrm (blockDid blk) s A →
      RecordKeptIn after t [tokenSlot t Posm.ownerOfBase] made.start A.start.state.world →
      ∀ g ∈ Frame.Run.spine A.run, Lp.owner (nodeWorldN g) t = Lp.owner made.start t :=
    fun nz _ frm start g mem => owner_of_recordKeptIn
      (((ownerCarry runs callsBack apartC apartRec nz made.start).frame _ frm start).1 g mem)
  have refl : ∀ w, RecordKeptIn after t [tokenSlot t Posm.ownerOfBase] w w :=
    fun _ => ⟨RecordAsUnder.refl _ _ _, fun _ _ => rfl⟩
  have atAfter : ∀ {s : Address} (nz : s ≠ 0) {G : Frame.Run.Node},
      ReachedFrame (blockDid blk) made inside after G → OwnerFrm (blockDid blk) s G →
      RecordKeptIn after t [tokenSlot t Posm.ownerOfBase] made.start G.start.state.world →
      Lp.owner after t = Lp.owner made.start t := by
    intro s nz G reached frm start
    obtain ⟨e, exit, same⟩ := reached.returns
    exact owner_of_recordKeptIn
      ((((ownerCarry runs callsBack apartC apartRec nz made.start).frame G frm start).2.1 e exit
        reached.finished).of_posm same.1)
  cases entry with
  | withoutUnlock =>
    obtain ⟨G, reached⟩ := reach made inside after hm (.inr posm.1) kept
    obtain ⟨recipient, nonzeroG, requestG, liqG⟩ := common G reached
    have frame := reached.scope.posmFrame recipient
    have sel : entrySelector G = selModifyLiquiditiesWithoutUnlock := by
      unfold entrySelector
      rw [requestG, actionsRequest,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
    have shortG : G.start.context.calldata.length < 2 ^ 32 := by rw [requestG]; exact short
    have heldAll := shell_lockHeld runs reached.scope recipient
      (by rw [sel]; exact List.mem_cons_of_mem _ List.mem_cons_self) nonzeroG
    obtain ⟨i, c, toManager, selC, keptC, -, -, own, only⟩ :=
      action_spine rounds runs callsBack reached.scope frame reached.finished settles low2 (.inl requestG)
        shortG nonzeroG heldAll
    have recG := withoutUnlock_recFrm runs reached.scope recipient nonzeroG requestG shortG spares
    have unl := entered_unlocked_of_modifyCall runs reached.scope reached.finished
      (fun h => CarryFrm.manager_ne_posm (h.symm.trans recipient)) c toManager selC keptC
    have startG : RecordKeptIn after t [tokenSlot t Posm.ownerOfBase] made.start G.start.state.world := by
      rw [← reached.start]; exact refl _
    have ownG : OwnerFrm (blockDid blk) (senderOf G) G := .unlocked recG reached.finished unl
    exact ⟨⟨G, reached.scope, frame, reached.finished, .inl requestG, shortG, i, c, toManager, selC, keptC,
      liqG.trans own, only, nodesOf nonzeroG ownG startG⟩, atAfter nonzeroG reached ownG startG⟩
  | unlocking deadline =>
    obtain ⟨G, reached, frame, i, u, uRecipient, uCaller, uData, uKept, uDone, uScope, uFrame, j, cb,
      cbRecipient, -, -, cbData, cbKept, cbDone, cbScope, cbFrame⟩ :=
      request_reached forks placed member hm posm kept request
    obtain ⟨recipient, nonzeroG, requestG, liqG⟩ := common G reached
    have sel : entrySelector G = selModifyLiquidities := by
      unfold entrySelector
      rw [requestG, actionsRequest, List.append_assoc, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
    have ctxU : u.childNode.start.context = u.f.message.context := enter_run_context u.entered
    have ctxA : cb.childNode.start.context = cb.f.message.context := enter_run_context cb.entered
    have dataA : cb.childNode.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after) := by
      rw [ctxA]; exact cbData
    have shortA : cb.childNode.start.context.calldata.length < 2 ^ 32 := by
      rw [dataA]
      simp only [actionsRequest, callbackRequest, List.length_append, List.length_drop, wordOf,
        U256.length_toBytes] at short ⊢
      omega
    have held := shell_lockHeld runs reached.scope recipient (by rw [sel]; exact List.mem_cons_self) nonzeroG
    have heldAll : ∀ x ∈ everywhere (did cb.childNode.run), HeldSeen (senderOf G) x := fun x mem =>
      held x (u.child_mem uKept x (cb.child_mem cbKept x mem))
    obtain ⟨k, c, toManager, selC, keptC, -, -, own, only⟩ :=
      action_spine rounds runs callsBack cbScope cbFrame cbDone settles low2 (.inr dataA) shortA nonzeroG heldAll
    have uNotMine : ¬ ByPosmToManager selModifyLiquidity u.made := by
      intro h
      have h2 : calldataSelector (unlockRequest (pay.before ++ a :: pay.after)) = selModifyLiquidity := by
        rw [← uData]; exact h.2.2
      rw [unlockRequest, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])] at h2
      exact absurd h2 (by decide +kernel)
    have uOurs : Lp.Ours u.f.message.context := .inl ⟨uRecipient, by rw [← ctxU]; exact uFrame.code⟩
    have cbNotMine : ¬ ByPosmToManager selModifyLiquidity cb.made := fun h =>
      CarryFrm.manager_ne_posm (h.2.1.symm.trans cbRecipient)
    have cbOurs : Lp.Ours cb.f.message.context := .inr ⟨cbRecipient, by rw [← ctxA]; exact cbFrame.code⟩
    have dataU : u.childNode.start.context.calldata = unlockRequest (pay.before ++ a :: pay.after) := by
      rw [ctxU]; exact uData
    have liq : ownLiq G = ownLiq cb.childNode := by
      rw [ownLiq_of_onlySpawn u (modify_onlySpawn sel frame reached.scope.facts.frameSized_core u.node_mem
          u.nodeSpawn), liqHere_hop u uNotMine uOurs uKept,
        ownLiq_of_onlySpawn cb (unlock_onlySpawn uFrame uDone uScope.facts.frameSized_core dataU cb.node_mem
          cb.nodeSpawn), liqHere_hop cb cbNotMine cbOurs cbKept]
    have recA := (modify_recFrm runs reached.scope recipient sel nonzeroG u uKept uData cb cbKept
      cbRecipient cbData spares).2.2
    have unlA := entered_unlocked_of_modifyCall runs cbScope cbDone
      (fun h => CarryFrm.manager_ne_posm (h.symm.trans (by rw [ctxA]; exact cbRecipient))) c toManager selC
      keptC
    have ownA : OwnerFrm (blockDid blk) (senderOf G) cb.childNode := .unlocked recA cbDone unlA
    obtain ⟨ownG, ownM⟩ := modify_ownerFrm runs reached.scope recipient sel u uKept uData cb ownA
    have startG : RecordKeptIn after t [tokenSlot t Posm.ownerOfBase] made.start G.start.state.world := by
      rw [← reached.start]; exact refl _
    have startM := (ownerChild runs callsBack apartC apartRec nonzeroG ownG startG u uKept).2
    have startA := (ownerChild runs callsBack apartC apartRec nonzeroG ownM startM cb cbKept).2
    exact ⟨⟨cb.childNode, cbScope, cbFrame, cbDone, .inr dataA, shortA, k, c, toManager, selC, keptC,
      liqG.trans (liq.trans own), only, nodesOf nonzeroG ownA startA⟩,
      atAfter nonzeroG reached ownG startG⟩

/-- **The owner word of a request's tokens is kept across its own action frame**
(`RequestKeepsOwnerBefore`), from the liquidity round's walk. -/
theorem requestKeepsOwnerBefore (rounds : LiquidityRoundCalls) : RequestKeepsOwnerBefore :=
  fun hist freshAt posmFreshAt readAt forks placed entry pay a settles low short blk member made inside
    after hm posm request kept nonzero t apartT =>
  (request_owner_core rounds hist freshAt posmFreshAt readAt forks placed entry pay a settles low short blk
    member made inside after hm posm request kept nonzero t apartT).1

/-- **The owner word of a request's tokens where it returns is as where it starts**
(`RequestKeepsOwnerAfter`), from the liquidity round's walk: the owner carry over the frame entered
at the request's start, read where that frame returns. The action frame and call the statement
names are not used. -/
theorem requestKeepsOwnerAfter (rounds : LiquidityRoundCalls) : RequestKeepsOwnerAfter :=
  fun hist freshAt posmFreshAt readAt forks placed entry pay a settles low short blk member made inside
    after hm posm request kept nonzero _ _ _ _ _ _ _ _ _ _ t apartT =>
  (request_owner_core rounds hist freshAt posmFreshAt readAt forks placed entry pay a settles low short blk
    member made inside after hm posm request kept nonzero t apartT).2

end Blanc.V4.Proof

import Blanc.Composition.Uniswap.V4.Proof.MintCarryLiq
import Blanc.Composition.Uniswap.V4.Proof.AsAskedSuccess
import Blanc.Composition.Uniswap.V4.Proof.IsolationNextToken
import Blanc.Composition.Uniswap.V4.Proof.IsolationLockerCarry
import Blanc.Lift.UniswapV4.PositionManager.ModifyNoStore

/-!
# Route Y, step D: the mint invariant over a kept request shell

Goal `blanc-uniswap-line-v1`, brief `v4-mac-mintcarry13-20261212`. A kept request shell `R` of a
block after `max freshAt posmFreshAt`, entered where the mint invariant holds, leaves it holding,
given the rule for its action frames (`ActionRule`; route Y, `actionMint_of`):

* `modifyLiquiditiesWithoutUnlock`: `R` is the action frame.
* `modifyLiquidities`: `R` stores nothing (`modifyLiquidities_noStore`) and makes one call, the
  manager's `unlock` (`RanAt.modifyFirstCall`); the `unlock` frame keeps `p`'s words
  (`manager_next_posWords`) and the position manager's; its callback to the position manager is
  an action frame, crossed by the rule (`shellCarry`, which jumps it); every other frame below `R`
  is one the mint carry examines (`mintCarryUnder`).

Below `R` no kept call runs a request shell (`shell_noShell`: `R`'s nonzero sender holds the lock).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## Below a shell -/

/-- **Below a kept request shell of a block after `max freshAt posmFreshAt`, no kept call runs a
request shell**: the shell's sender holds the lock below it (`shell_lockHeld`), and a kept call
entered under a nonzero holder runs no shell (the argument of `mint_nested`). -/
theorem shell_noShell {hist : History} {freshAt posmFreshAt readAt : Nat} {read : World} {t : U256}
    {p : Pos} (ctx : MintCtx hist freshAt posmFreshAt readAt read t p) {blk : Block.Run hist.cfg}
    (member : blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1)) {R : Frame.Run.Node}
    (scopeR : ScopeFrame (blockDid blk) R) (recipientR : R.start.context.recipient = Posm.addr)
    (entryR : entrySelector R ∈ shellSelectors) (nonzero : senderOf R ≠ 0) :
    ∀ made inside after, Item.call made inside after ∈ everywhere (did R.run) →
      succeeded made.result = true → ¬ ShellCall made.message.context := by
  have placedMax : ContractsInPlaceBy hist freshAt posmFreshAt (max freshAt posmFreshAt) :=
    ⟨ctx.placed.1, Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  obtain ⟨runs, -, reach⟩ := call_reached ctx.forks placedMax member
  have held := shell_lockHeld runs scopeR recipientR entryR nonzero
  intro made inside after mem kept shell
  obtain ⟨G', reached'⟩ := reach made inside after (scopeR.listed _ mem) (.inr shell.1) kept
  exact absurd shell ((held _ mem reached'.ranCode).2 kept)

/-- **The mint carry below a list of items with no kept shell call**: the rules of `mintCarry`
over the frames `MintFrm` admits below `U`, in a block after `max freshAt posmFreshAt`; nothing is
jumped there. -/
theorem mintCarryUnder {hist : History} {freshAt posmFreshAt readAt : Nat} {read : World} {t : U256}
    {p : Pos} (ctx : MintCtx hist freshAt posmFreshAt readAt read t p) {blk : Block.Run hist.cfg}
    (member : blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1))
    (runs : PosmCodeRunsIn (blockDid blk)) (callsBack : ManagerCallsBackToUnlocker (blockDid blk))
    (apartM : ManagerApartIn (blockDid blk) p) {U : List Item}
    (noShell : ∀ made inside after, Item.call made inside after ∈ U → succeeded made.result = true →
      ¬ ShellCall made.message.context) :
    SpineCarry (fun F => MintFrm (blockDid blk) F ∧ Under U F) MintJumped (MintInv hist t p)
      (MintSeen hist t p) := by
  constructor
  case instruction =>
    intros
    trivial
  case next =>
    intro F i c frm upTo
    by_cases recipient : F.start.context.recipient = Posm.addr
    · by_cases callback : entrySelector F = selCallbackEntry
      · exact frm.1.next_strangerCallback recipient callback c upTo
      · exact mint_posmNext ctx member c frm.1 recipient callback upTo
    · let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
      have at_ : (Frame.Run.spine F.run)[i]? = some node := c.onSpine
      have mem : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? at_
      have inv : MintInv hist t p c.r.state.world := upTo i (Nat.le_refl i) node at_
      have ctxF : c.r.context = F.start.context := spine_context F.run node mem
      refine inv.of_words (c.sload_other (frm.1.scope.posmCoded mem) (by rw [ctxF]; exact recipient)) ?_
      by_cases mgr : F.start.context.recipient = manager
      · exact manager_next_posWords ctx.owner apartM frm.1.scope mgr frm.1.finished
          (fun sel posm => (frm.1.notAction mgr posm).1 sel) c
      · exact fun _ _ => c.sload_other (frm.1.scope.managerCoded mem) (by rw [ctxF]; exact mgr) _
  case halt =>
    intro F i c frm upTo
    by_cases recipient : F.start.context.recipient = Posm.addr
    · exact frm.1.halt_posm recipient c upTo
    · exact frm.1.halt_other recipient c upTo
  case callDone =>
    intro F i c frm upTo
    exact frm.1.callDone c upTo
  case enter =>
    intro F i c frm upTo
    exact frm.1.enter c upTo
  case rollback =>
    intro F i c _ upTo failed
    exact c.rollback_of_words (mintInv_readsWords hist t p) failed (upTo i (Nat.le_refl i) c.node c.onSpine)
  case jumped =>
    intro F made inside after frm mem jump kept _
    exact absurd jump (noShell _ _ _ (frm.2 _ mem) kept)
  case descend =>
    intro F i c frm _ _ kept notJumped
    exact ⟨frm.1.descend runs callsBack c kept notJumped, fun x hx => frm.2 x (c.child_mem kept x hx)⟩
  case returned =>
    intro F i c frm _ kept _ exits
    exact frm.1.returned c kept exits
  case callSeen =>
    intro F i c _ _ entry _
    exact fun _ _ => entry

/-! ## The `modifyLiquidities` shell -/

/-- **A callback the manager sends to the position manager.** -/
def CbCall (made : Call) : Prop :=
  made.message.context.recipient = Posm.addr ∧
    calldataSelector made.message.context.calldata = selCallbackEntry ∧
    made.message.context.caller = manager

/-- **The calls the shell carry jumps**: request shells and the manager's callbacks. -/
def ShellJumped (made : Call) : Prop := ShellCall made.message.context ∨ CbCall made

/-- **The manager's `unlock` frame below a list of items.** -/
structure ShellUnlockFrm (L U : List Item) (F : Frame.Run.Node) : Prop where
  scope : ScopeFrame L F
  mgr : F.start.context.recipient = manager
  entry : entrySelector F = selUnlockSent
  finished : Frame.rawFinished F.exit = true
  under : Under U F

/-- **The frames the shell carry examines**: below `R`, the frames the mint carry examines, the
manager's `unlock` frames, and `R` itself. -/
def ShellFrm (L : List Item) (R : Frame.Run.Node) (F : Frame.Run.Node) : Prop :=
  (MintFrm L F ∧ Under (everywhere (did R.run)) F) ∨ F = R ∨ ShellUnlockFrm L (everywhere (did R.run)) F

/-- **A plain step of the `modifyLiquidities` frame keeps the mint invariant**: it stores nothing
(`modifyLiquidities_noStore`), and keeps the manager's words. -/
theorem modify_next {hist : History} {t : U256} {p : Pos} {L : List Item} {R : Frame.Run.Node}
    (scopeR : ScopeFrame L R) (recipientR : R.start.context.recipient = Posm.addr)
    (entryR : entrySelector R = selModifyLiquidities) {i : Nat} (c : NextAt R i)
    (inv : MintInv hist t p c.r.state.world) : MintInv hist t p c.state.world := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have mem : node ∈ Frame.Run.spine R.run := List.mem_of_getElem? c.onSpine
  have ctxR : c.r.context = R.start.context := spine_context R.run node mem
  have frame := scopeR.posmFrame recipientR
  have none := Blanc.Lift.UniswapV4.PositionManager.CallSites.modifyLiquidities_noStore frame.code
    frame.entered.pc frame.entered.stack (modifyFrame_word entryR)
  refine mintInv_respect hist t p _ _ ⟨fun k => ?_, fun k => c.sload_other (scopeR.managerCoded mem)
    (by rw [ctxR, recipientR]; exact CarryFrm.manager_ne_posm.symm) _⟩ inv
  unfold sload
  exact congrArg U256.toNat (Blanc.Lift.next_sload_eq (.inl (scopeR.posmCoded mem)) c.stepped
    fun op _ _ => none node mem ⟨op, _, _, rfl⟩)

/-- **A plain step of the manager's `unlock` frame keeps the mint invariant**: it keeps the
position manager's words, and `p`'s (it is no `modifyLiquidity`). -/
theorem unlock_next {hist : History} {t : U256} {p : Pos} {L U : List Item} (owner : p.owner = Posm.addr)
    (apartM : ManagerApartIn L p) {F : Frame.Run.Node} (frm : ShellUnlockFrm L U F) {i : Nat}
    (c : NextAt F i) (inv : MintInv hist t p c.r.state.world) : MintInv hist t p c.state.world := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have mem : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have ctxF : c.r.context = F.start.context := spine_context F.run node mem
  exact inv.of_words (c.sload_other (frm.scope.posmCoded mem)
      (by rw [ctxF, frm.mgr]; exact CarryFrm.manager_ne_posm))
    (manager_next_posWords owner apartM frm.scope frm.mgr frm.finished
      (fun sel => absurd (frm.entry.symm.trans sel) (by decide +kernel)) c)

/-- **The child of a kept call of a `modifyLiquidities` frame is the manager's `unlock` frame.** -/
theorem modify_child {L : List Item} (runs : PosmCodeRunsIn L) {R : Frame.Run.Node}
    (scopeR : ScopeFrame L R) (recipientR : R.start.context.recipient = Posm.addr)
    (entryR : entrySelector R = selModifyLiquidities) {i : Nat} (c : RanAt R i)
    (kept : succeeded c.made.result = true) : ShellUnlockFrm L (everywhere (did R.run)) c.childNode := by
  obtain ⟨-, toMgr, sel⟩ := c.modifyFirstCall scopeR recipientR entryR
  have ctxChild : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
  refine ⟨scopeR.child runs c kept, ?_, ?_,
    Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept),
    fun x hx => c.child_mem kept x hx⟩
  · change c.cr.context.recipient = _
    rw [ctxChild]
    exact toMgr
  · change calldataSelector c.cr.context.calldata = _
    rw [ctxChild]
    exact sel

/-- **The shell carry**: over the frames below a `modifyLiquidities` frame `R` (and `R`), jumping
request shells (none is kept below `R`) and the manager's callbacks, which the action rule
`cbRule` crosses. -/
theorem shellCarry {hist : History} {freshAt posmFreshAt readAt : Nat} {read : World} {t : U256}
    {p : Pos} (ctx : MintCtx hist freshAt posmFreshAt readAt read t p) {blk : Block.Run hist.cfg}
    (member : blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1))
    (runs : PosmCodeRunsIn (blockDid blk)) (callsBack : ManagerCallsBackToUnlocker (blockDid blk))
    (apartM : ManagerApartIn (blockDid blk) p) {R : Frame.Run.Node}
    (scopeR : ScopeFrame (blockDid blk) R) (recipientR : R.start.context.recipient = Posm.addr)
    (entryR : entrySelector R = selModifyLiquidities)
    (noShell : ∀ made inside after, Item.call made inside after ∈ everywhere (did R.run) →
      succeeded made.result = true → ¬ ShellCall made.message.context)
    (cbRule : ∀ made inside after, Item.call made inside after ∈ everywhere (did R.run) → CbCall made →
      succeeded made.result = true → MintInv hist t p made.start → MintInv hist t p after) :
    SpineCarry (ShellFrm (blockDid blk) R) ShellJumped (MintInv hist t p) (fun _ => True) := by
  have base := mintCarryUnder ctx member runs callsBack apartM noShell
  have underR : ∀ {F}, ShellFrm (blockDid blk) R F → Under (everywhere (did R.run)) F := by
    rintro F (frm | rfl | frm)
    · exact frm.2
    · exact fun _ h => h
    · exact frm.under
  have scopeOf : ∀ {F}, ShellFrm (blockDid blk) R F → ScopeFrame (blockDid blk) F := by
    rintro F (frm | rfl | frm)
    · exact frm.1.scope
    · exact scopeR
    · exact frm.scope
  constructor
  case instruction =>
    intros
    trivial
  case next =>
    rintro F i c (frm | rfl | frm) upTo
    · exact base.next c frm upTo
    · exact modify_next scopeR recipientR entryR c
        (upTo i (Nat.le_refl i) ⟨c.r, c.out, .next c.stepped c.rest⟩ c.onSpine)
    · exact unlock_next ctx.owner apartM frm c
        (upTo i (Nat.le_refl i) ⟨c.r, c.out, .next c.stepped c.rest⟩ c.onSpine)
  case halt =>
    intro F i c frm upTo
    exact scope_halt (mintInv_respect hist t p) (scopeOf frm) c
      (upTo i (Nat.le_refl i) ⟨c.r, c.out, .halt c.stepped⟩ c.onSpine)
  case callDone =>
    intro F i c frm upTo
    exact ⟨(scope_callDone (mintInv_respect hist t p) (scopeOf frm) c
      (upTo i (Nat.le_refl i) ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
        c.onSpine)).1, trivial⟩
  case enter =>
    intro F i c frm upTo
    exact scope_enter (mintInv_respect hist t p) (scopeOf frm) c (upTo i (Nat.le_refl i) c.node c.onSpine)
  case rollback =>
    intro F i c _ upTo failed
    exact c.rollback_of_words (mintInv_readsWords hist t p) failed (upTo i (Nat.le_refl i) c.node c.onSpine)
  case jumped =>
    intro F made inside after frm mem jump kept inv
    have memR := underR frm _ mem
    rcases jump with shell | cb
    · exact absurd shell (noShell _ _ _ memR kept)
    · exact ⟨cbRule _ _ _ memR cb kept inv, fun _ _ => trivial⟩
  case descend =>
    rintro F i c (frm | rfl | frm) _ _ kept notJumped
    · exact .inl ⟨frm.1.descend runs callsBack c kept (fun h => notJumped (.inl h)),
        fun x hx => frm.2 x (c.child_mem kept x hx)⟩
    · exact .inr (.inr (modify_child runs scopeR recipientR entryR c kept))
    · refine .inl ⟨mgr_descend runs frm.scope frm.mgr c (fun caller recipient sel => ?_) kept
        (fun h => notJumped (.inl h)), fun x hx => frm.under x (c.child_mem kept x hx)⟩
      exact notJumped (.inr ⟨recipient, sel, caller⟩)
  case returned =>
    intro F i c frm _ kept _ exits
    exact scope_returned (mintInv_respect hist t p) (scopeOf frm) c kept exits
  case callSeen =>
    intros
    trivial

/-- **A kept `modifyLiquidities` shell carries the mint invariant**, given the action rule for the
manager's callbacks below it. -/
theorem modifyShell_mintInv {hist : History} {freshAt posmFreshAt readAt : Nat} {read : World}
    {t : U256} {p : Pos} (ctx : MintCtx hist freshAt posmFreshAt readAt read t p)
    {blk : Block.Run hist.cfg} (member : blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1))
    (runs : PosmCodeRunsIn (blockDid blk)) (callsBack : ManagerCallsBackToUnlocker (blockDid blk))
    (apartM : ManagerApartIn (blockDid blk) p) {R : Frame.Run.Node}
    (scopeR : ScopeFrame (blockDid blk) R) (recipientR : R.start.context.recipient = Posm.addr)
    (entryR : entrySelector R = selModifyLiquidities) (nonzero : senderOf R ≠ 0)
    (cbRule : ∀ made inside after, Item.call made inside after ∈ everywhere (did R.run) → CbCall made →
      succeeded made.result = true → MintInv hist t p made.start → MintInv hist t p after)
    (start : MintInv hist t p R.start.state.world) :
    ∀ e, R.exit = .ok e → Frame.rawFinished R.exit = true → MintInv hist t p e.state.world := by
  have noShell := shell_noShell ctx member scopeR recipientR
    (by rw [entryR]; exact List.mem_cons_self) nonzero
  exact ((shellCarry ctx member runs callsBack apartM scopeR recipientR entryR noShell cbRule).frame R
    (.inr (.inl rfl)) start).2.1

/-! ## The request obligation from the action rule -/

/-- **The action rule** of a block: an action frame of the scope, below a kept request shell `R`
of the scope sent by a nonzero sender, entered where the mint invariant holds, leaves it holding
at its finished exit (route Y, `actionMint_of`). -/
def ActionRule (hist : History) (t : U256) (p : Pos) (blk : Block.Run hist.cfg) : Prop :=
  ∀ {R A : Frame.Run.Node}, ScopeFrame (blockDid blk) R → R.start.context.recipient = Posm.addr →
    entrySelector R ∈ shellSelectors → senderOf R ≠ 0 →
    ScopeFrame (blockDid blk) A → A.start.context.recipient = Posm.addr →
    (entrySelector A = selModifyLiquiditiesWithoutUnlock ∨ entrySelector A = selCallbackEntry) →
    Frame.rawFinished A.exit = true → (∀ x ∈ everywhere (did A.run), x ∈ everywhere (did R.run)) →
    MintInv hist t p A.start.state.world → ∀ e, A.exit = .ok e → MintInv hist t p e.state.world

/-- **(a), the request obligation, from the action rule**: a kept request shell of a block after
`max freshAt posmFreshAt`, entered where the mint invariant holds, leaves it holding. A
`modifyLiquiditiesWithoutUnlock` shell is an action frame; a `modifyLiquidities` shell crosses by
the shell carry, whose callbacks are action frames (`modifyShell_mintInv`). -/
theorem request_of_rule {hist : History} {freshAt posmFreshAt readAt : Nat} {read : World} {t : U256}
    {p : Pos} (ctx : MintCtx hist freshAt posmFreshAt readAt read t p) {blk : Block.Run hist.cfg}
    (member : blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1)) (rule : ActionRule hist t p blk)
    {made : Call} {inside : List Item} {after : World}
    (hm : Item.call made inside after ∈ everywhere (blockDid blk))
    (shell : ShellCall made.message.context) (kept : succeeded made.result = true)
    (start : MintInv hist t p made.start) : MintInv hist t p after := by
  have placedMax : ContractsInPlaceBy hist freshAt posmFreshAt (max freshAt posmFreshAt) :=
    ⟨ctx.placed.1, Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  have inHist : blk ∈ hist.runs := List.mem_of_mem_drop member
  obtain ⟨j, hj, later, rfl⟩ := exists_getElem_of_mem_drop member
  have memberP : hist.runs[j] ∈ hist.runs.drop (posmFreshAt + 1) := getElem_mem_drop hj (by omega)
  have memberF : hist.runs[j] ∈ hist.runs.drop (freshAt + 1) := getElem_mem_drop hj (by omega)
  have callsBack : ManagerCallsBackToUnlocker (blockDid hist.runs[j]) :=
    managerCallbackStatement hist freshAt posmFreshAt readAt ctx.forks ctx.placed _ memberF
  have apartM : ManagerApartIn (blockDid hist.runs[j]) p := by
    rw [← ctx.record]
    exact managerApart_of_block inHist ctx.apart.1
  obtain ⟨runs, -, reach⟩ := call_reached ctx.forks placedMax member
  obtain ⟨G, reached⟩ := reach made inside after hm (.inr shell.1) kept
  have recipient : G.start.context.recipient = Posm.addr := by rw [← reached.context]; exact shell.1
  have entry : entrySelector G ∈ shellSelectors := by
    unfold entrySelector
    rw [← reached.context]
    exact shell.2
  have nonzero : senderOf G ≠ 0 := by
    have runsPosm : Lp.RunsPosm made.message.context :=
      ⟨shell.1, by rw [reached.context]; exact reached.scope.posmExec recipient⟩
    unfold senderOf
    rw [← reached.context]
    exact ctx.noZero _ memberP made inside after hm runsPosm
  have startG : MintInv hist t p G.start.state.world := reached.start ▸ start
  obtain ⟨e, exit, same⟩ := reached.returns
  refine mintInv_respect hist t p _ _ same ?_
  simp only [shellSelectors, List.mem_cons, List.not_mem_nil, or_false] at entry
  rcases entry with entryU | entryW
  · refine modifyShell_mintInv ctx member runs callsBack apartM reached.scope recipient entryU nonzero
      ?_ startG e exit reached.finished
    intro made' inside' after' mem' cb kept' start'
    obtain ⟨A, reachedA⟩ := reach made' inside' after' (reached.scope.listed _ mem') (.inr cb.1) kept'
    have recipientA : A.start.context.recipient = Posm.addr := by rw [← reachedA.context]; exact cb.1
    have entryA : entrySelector A = selCallbackEntry := by
      unfold entrySelector
      rw [← reachedA.context]
      exact cb.2.1
    have under : ∀ x ∈ everywhere (did A.run), x ∈ everywhere (did G.run) := by
      rw [← reachedA.insideEq]
      exact everywhere_inside _ mem'
    obtain ⟨e', exit', same'⟩ := reachedA.returns
    exact mintInv_respect hist t p _ _ same' (rule reached.scope recipient
      (by rw [entryU]; exact List.mem_cons_self) nonzero reachedA.scope recipientA (.inr entryA)
      reachedA.finished under (reachedA.start ▸ start') e' exit')
  · exact rule reached.scope recipient (by rw [entryW]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      nonzero reached.scope recipient (.inl entryW) reached.finished (fun _ h => h) startG e exit

end Blanc.V4.Proof

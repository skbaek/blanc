import Blanc.Composition.Uniswap.V4.Proof.MintCarryAction

/-!
# Route Y: the manager's `modifyLiquidity` crossing (`liqCross`)

Goal `blanc-uniswap-line-v1`, brief `v4-mac-mintcarry12-20261212`. Outside the burn window, a kept
`modifyLiquidity` call `c` of an action frame `A` to the manager carries the mint invariant from
where it is made to where it returns (`liqCross`, the premise of `actRan`). Let `M` be the manager's
frame the call runs and `q` the position it names.

* `q ≠ p`: `M`'s own stores reach `p`'s words only if `M` names `p` (`positionStoresOwned`), and
  never the position manager's; `M`'s calls (hooks) run frames the mint carry examines
  (`liqM_descend`). The invariant is carried over `M` by the mint carry extended with `M`
  (`extendCarry`).
* `q = p`: the call's own world gives the record (`CallRecordAt`): a removal of all of `p`'s
  liquidity leaves `p` empty (`BurnRemovesIn`); otherwise the token has an owner, its filed key's
  preimage was hashed by `A`, and the record names `p` or another key is filed for good under `p`'s
  prefix (`MintNamed`). `MintNamed` reads only the position manager's words and is carried over `M`
  and its hooks (`namedCarry`); where `M` returns, a nonzero liquidity of `p` has a nonzero tick
  spacing (`CallsZeroSpacing`), so the invariant holds.

Every carry here ranges over frames below `A` (`Under`), where no kept call runs a request shell.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## Rules of a frame of the scope for an invariant of the two contracts' storage -/

theorem readsWords_of_respect {Inv : World → Prop} (resp : BooksRespect Inv) : ReadsWords Inv :=
  fun _ _ _ accounts inv => resp _ _ (.of_storage (accounts _) (accounts _)) inv

section Scope

variable {Inv : World → Prop} {L : List Item} {F : Frame.Run.Node} {i : Nat}

theorem scope_enter (resp : BooksRespect Inv) (scope : ScopeFrame L F) (c : RanAt F i)
    (inv : Inv c.r.state.world) : Inv c.cr.state.world :=
  resp _ _ ⟨(callRan_entry_words (n := c.node) rfl (scope.posmCoded c.node_mem)).1,
    (callRan_entry_words (n := c.node) rfl (scope.managerCoded c.node_mem)).1⟩ inv

theorem scope_returned (resp : BooksRespect Inv) (scope : ScopeFrame L F) (c : RanAt F i)
    (kept : succeeded c.made.result = true) (exits : ∀ e, c.raw = .ok e → Inv e.state.world) :
    Inv c.state.world := by
  obtain ⟨e, rawEq, keptP⟩ := c.returned_kept (scope.posmCoded c.node_mem) kept
  obtain ⟨e', rawEq', keptM⟩ := c.returned_kept (scope.managerCoded c.node_mem) kept
  rw [rawEq] at rawEq'
  cases rawEq'
  exact resp _ _ (.of_storage keptP.storage keptM.storage) (exits e rawEq)

theorem scope_callDone (resp : BooksRespect Inv) (scope : ScopeFrame L F) (c : DoneAt F i)
    (inv : Inv c.r.state.world) : Inv c.state.world ∧ Inv c.f.enteredWorld := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  obtain ⟨-, kept⟩ := c.kept
  have kp := kept Posm.addr (.inr (scope.posmCoded member))
  have km := kept manager (.inr (scope.managerCoded member))
  exact ⟨resp _ _ (.of_storage kp.storage km.storage) inv,
    resp _ _ ⟨callDone_entry_words (a := Posm.addr) (n := node) rfl,
      callDone_entry_words (a := manager) (n := node) rfl⟩ inv⟩

theorem scope_haltOther (resp : BooksRespect Inv) (scope : ScopeFrame L F)
    (recipient : F.start.context.recipient ≠ Posm.addr) (c : HaltAt F i) (inv : Inv c.r.state.world) :
    ∀ e, c.out = .ok e → Frame.rawFinished c.out = true → Inv e.state.world := by
  intro e out finished
  let node : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have ctx : c.r.context = F.start.context := spine_context F.run node member
  have posmS := c.storage_kept (protected_of_code (scope.posmCoded member))
    (.inl (by rw [ctx]; exact recipient)) e out finished
  have safe : c.r.context.recipient ≠ manager ∨ c.r.getOp ≠ some (.halt .selfdestruct) := by
    by_cases mgr : F.start.context.recipient = manager
    · exact .inr (code_spine_safe (a := manager) (code := managerCode) scope.facts.entered.pc
        scope.facts.executes node member (by rw [ctx]; exact mgr)).1
    · exact .inl (by rw [ctx]; exact mgr)
  have mgrS := c.storage_kept (protected_of_code (scope.managerCoded member)) safe e out finished
  exact resp _ _ (.of_storage posmS mgrS) inv

theorem scope_haltPosm (resp : BooksRespect Inv) (scope : ScopeFrame L F)
    (recipient : F.start.context.recipient = Posm.addr) (c : HaltAt F i) (inv : Inv c.r.state.world) :
    ∀ e, c.out = .ok e → Frame.rawFinished c.out = true → Inv e.state.world := by
  intro e out finished
  let node : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have frame := scope.posmFrame recipient
  rcases e with ⟨o, s⟩ | ⟨o, s⟩ | ⟨o, s⟩
  · have stepped : step c.r = .ok (.exit (.finished o s)) := by
      have h0 := c.stepped
      rw [out] at h0
      exact h0
    have state : s.world.state = c.r.state.world.state :=
      (finished_step_state (frame.not_selfdestruct member) stepped).1
    refine resp _ _ (SameBooks.of_storage ?_ ?_) inv <;>
      exact congrArg (fun st : State => (st.get _).storage) state
  · rw [out] at finished
    cases finished
  · rw [out] at finished
    cases finished

theorem scope_halt (resp : BooksRespect Inv) (scope : ScopeFrame L F) (c : HaltAt F i)
    (inv : Inv c.r.state.world) :
    ∀ e, c.out = .ok e → Frame.rawFinished c.out = true → Inv e.state.world := by
  by_cases recipient : F.start.context.recipient = Posm.addr
  · exact scope_haltPosm resp scope recipient c inv
  · exact scope_haltOther resp scope recipient c inv

/-- A plain step of a frame not of the position manager keeps the position manager's words. -/
theorem scope_next_posmOther (scope : ScopeFrame L F) (recipient : F.start.context.recipient ≠ Posm.addr)
    (c : NextAt F i) : ∀ k, sload Posm.addr c.state.world k = sload Posm.addr c.r.state.world k := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have ctx : c.r.context = F.start.context := spine_context F.run node member
  exact c.sload_other (scope.posmCoded member) (by rw [ctx]; exact recipient)

end Scope

/-- **A plain step of a callback a stranger sent keeps both contracts' books** (the
`onlyPoolManager` check comes before every store). -/
theorem MintFrm.strangerCallback_books {L : List Item} {F : Frame.Run.Node} (frm : MintFrm L F)
    (recipient : F.start.context.recipient = Posm.addr) (callback : entrySelector F = selCallbackEntry)
    {i : Nat} (c : NextAt F i) : SameBooks c.r.state.world c.state.world := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have ctx : c.r.context = F.start.context := spine_context F.run node member
  have frame := frm.scope.posmFrame recipient
  have none := callback_noSStore_of_notManager callback frame frm.scope.facts.frameSized_core
    (frm.notCallback recipient callback)
  refine ⟨fun k => ?_, fun k => c.sload_other (frm.scope.managerCoded member)
    (by rw [ctx, recipient]; exact CarryFrm.manager_ne_posm.symm) _⟩
  unfold sload
  exact congrArg U256.toNat (Blanc.Lift.next_sload_eq (.inl (frm.scope.posmCoded member)) c.stepped
    fun op _ _ => none node member ⟨op, _, _, rfl⟩)

/-! ## The invariant's cases without the liquidity condition -/

/-- `MintNamed` reads only the position manager's words. -/
theorem MintNamed.of_posm {hist : History} {t : U256} {p : Pos} {w w' : World}
    (h : MintNamed hist t p w) (posm : ∀ k, sload Posm.addr w' k = sload Posm.addr w k) :
    MintNamed hist t p w' := by
  have hO : Lp.owner w' t = Lp.owner w t := by
    unfold Lp.owner
    rw [posm]
  have hI : Posm.info w' t = Posm.info w t := posm _
  have hF : ∀ J, filedUnder w' J = filedUnder w J := by
    intro J
    unfold filedUnder
    simp only [posm]
  have hP : Lp.position w' t = Lp.position w t := by
    unfold Lp.position Lp.poolKey
    rw [hI, hF]
  unfold MintNamed FiledOther Posm.poolKeyPre
  rw [hO, hP, hI, hF]
  exact h

theorem mintNamed_respect (hist : History) (t : U256) (p : Pos) : BooksRespect (MintNamed hist t p) :=
  fun _ _ same h => h.of_posm same.1

/-- **The named case and the spacing give the invariant.** -/
theorem MintNamed.mintInv {hist : History} {t : U256} {p : Pos} {w : World} (h : MintNamed hist t p w)
    (spacing : positionLiquidity w p ≠ 0 → p.key.tickSpacing.val ≠ 0) : MintInv hist t p w := by
  intro nonzero
  rcases h with ⟨owner, position, hashedPre⟩ | other
  · exact .inl ⟨owner, position, hashedPre, spacing nonzero⟩
  · exact .inr other

/-! ## The manager's liquidity frame -/

/-- **The child of a kept call of a manager frame `M` of the scope is a frame the mint carry
examines**, when it runs no request shell and is no callback to the position manager: a
position-manager child sent by the manager is not `multicall` (`managerFrame_spawn_ne_multicall`),
and a manager child is sent by `M`'s own account, the manager (the manager makes no
`DELEGATECALL`). -/
theorem mgr_descend {L : List Item} (runs : PosmCodeRunsIn L) {M : Frame.Run.Node}
    (scopeM : ScopeFrame L M) (mgr : M.start.context.recipient = manager) {j : Nat} (d : RanAt M j)
    (notCb : d.f.message.context.caller = manager → d.f.message.context.recipient = Posm.addr →
      calldataSelector d.f.message.context.calldata = selCallbackEntry → False)
    (kept : succeeded d.made.result = true) (notJumped : ¬ MintJumped d.made) : MintFrm L d.childNode := by
  have member := d.node_mem
  have ctxChild : d.cr.context = d.f.message.context := Frame.enter_run_context d.entered
  have ctxP : d.r.context = M.start.context := spine_context M.run d.node member
  have noGas : d.r.context.block.rules.stateGas = none := by
    rw [ctxP]
    exact scopeM.facts.noStateGas
  obtain ⟨op, hop, route⟩ := step_spawn_callerRoute d.stepped noGas
  rw [ctxP] at route
  have senderC : senderOf d.childNode = d.f.message.context.caller := by
    change d.cr.context.caller = _
    rw [ctxChild]
  have recipientC : d.childNode.start.context.recipient = d.f.message.context.recipient := by
    change d.cr.context.recipient = _
    rw [ctxChild]
  have selC : entrySelector d.childNode = calldataSelector d.f.message.context.calldata := by
    change calldataSelector d.cr.context.calldata = _
    rw [ctxChild]
  have noDelegate : op ≠ .delegatecall := by
    intro hd
    subst hd
    exact (code_spine_safe (a := manager) (code := managerCode) scopeM.facts.entered.pc
      scopeM.facts.executes d.node member (by change d.r.context.recipient = manager; rw [ctxP]; exact mgr)).2.1 hop
  have callerM : d.f.message.context.caller = manager := by
    rcases route with callerEq | ⟨hd, -, -⟩
    · exact callerEq.trans mgr
    · exact absurd hd noDelegate
  refine ⟨scopeM.child runs d kept,
    Frame.finished_of_settlementCommits ((succeeded_bind_settle d.f d.raw).symm.trans kept), ?_, ?_, ?_, ?_⟩
  · change ¬ ShellCall d.cr.context
    rw [ctxChild]
    exact notJumped
  · intro _ _
    rw [selC]
    have ne := Blanc.Lift.UniswapV4.PoolManager.managerFrame_spawn_ne_multicall
      (scopeM.facts.executes mgr) scopeM.facts.entered.pc scopeM.facts.noStateGas
      (entryFacts_spine_memPotential scopeM.facts) member d.nodeSpawn
    exact ne
  · intro recipient sel _
    rw [recipientC] at recipient
    rw [selC] at sel
    exact notCb callerM recipient sel
  · intro _ sender
    rw [senderC, callerM] at sender
    exact absurd sender CarryFrm.manager_ne_posm

/-- **The child of a kept call of the manager's `modifyLiquidity` frame `M`** is a frame the mint
carry examines, when it runs no request shell: the manager sends a callback only from `unlock`
(`ManagerCallsBackToUnlocker`), which `M` is not. -/
theorem liqM_descend {L : List Item} (callsBack : ManagerCallsBackToUnlocker L) {M : Frame.Run.Node}
    (runs : PosmCodeRunsIn L) (scopeM : ScopeFrame L M) (mgr : M.start.context.recipient = manager)
    (entryM : entrySelector M = selModifyLiquidity) {j : Nat} (d : RanAt M j)
    (kept : succeeded d.made.result = true) (notJumped : ¬ MintJumped d.made) : MintFrm L d.childNode := by
  refine mgr_descend runs scopeM mgr d (fun _ _ sel => ?_) kept notJumped
  have ctxP : d.r.context = M.start.context := spine_context M.run d.node d.node_mem
  obtain ⟨unlockSel, -⟩ := callsBack d.made _ _ (scopeM.item_mem d) d.r.context rfl
    (by rw [ctxP]; exact mgr) (by rw [ctxP]; exact scopeM.facts.executes mgr) sel
  rw [ctxP] at unlockSel
  have e : entrySelector M = selUnlockSent := unlockSel
  rw [entryM] at e
  exact absurd e (by decide +kernel)

/-- **The mint carry extended by the manager's frame `M`**, over the frames below `U`: frames the
base carry admits, and `M`, whose plain steps keep the invariant (`mNext`) and whose kept calls
run frames the base admits (`liqM_descend`). Below `U` no kept call runs a request shell. -/
theorem extendCarry {Inv : World → Prop} {Seen : Item → Prop} {L U : List Item}
    (base : SpineCarry (fun F => MintFrm L F ∧ Under U F) MintJumped Inv Seen)
    (resp : BooksRespect Inv) (seenStep : ∀ s, Seen (.step s))
    (seenCall : ∀ made inside after, Inv made.start → Seen (.call made inside after))
    (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    (noShell : ∀ made inside after, Item.call made inside after ∈ U → succeeded made.result = true →
      ¬ ShellCall made.message.context)
    {M : Frame.Run.Node} (scopeM : ScopeFrame L M) (mgr : M.start.context.recipient = manager)
    (entryM : entrySelector M = selModifyLiquidity)
    (mNext : ∀ {j} (d : NextAt M j), SpineUpTo Inv M j → Inv d.state.world) :
    SpineCarry (fun F => (MintFrm L F ∨ F = M) ∧ Under U F) MintJumped Inv Seen where
  instruction := by
    rintro F i n ⟨frm | rfl, under⟩ at_ upTo
    · exact base.instruction ⟨frm, under⟩ at_ upTo
    · exact seenStep _
  next := by
    rintro F i c ⟨frm | rfl, under⟩ upTo
    · exact base.next c ⟨frm, under⟩ upTo
    · exact mNext c upTo
  halt := by
    rintro F i c ⟨frm | rfl, under⟩ upTo
    · exact base.halt c ⟨frm, under⟩ upTo
    · exact scope_halt resp scopeM c (upTo i (Nat.le_refl i) _ c.onSpine)
  callDone := by
    rintro F i c ⟨frm | rfl, under⟩ upTo
    · exact base.callDone c ⟨frm, under⟩ upTo
    · obtain ⟨after, entered⟩ := scope_callDone resp scopeM c (upTo i (Nat.le_refl i) _ c.onSpine)
      exact ⟨after, seenCall _ _ _ entered⟩
  enter := by
    rintro F i c ⟨frm | rfl, under⟩ upTo
    · exact base.enter c ⟨frm, under⟩ upTo
    · exact scope_enter resp scopeM c (upTo i (Nat.le_refl i) c.node c.onSpine)
  rollback := by
    rintro F i c ⟨frm | rfl, under⟩ upTo failed
    · exact base.rollback c ⟨frm, under⟩ upTo failed
    · exact c.rollback_of_words (readsWords_of_respect resp) failed (upTo i (Nat.le_refl i) c.node c.onSpine)
  jumped := by
    rintro F made inside after ⟨frm | rfl, under⟩ mem jump kept inv
    · exact base.jumped ⟨frm, under⟩ mem jump kept inv
    · exact absurd jump (noShell _ _ _ (under _ mem) kept)
  descend := by
    rintro F i c ⟨frm | rfl, under⟩ upTo entered kept notJumped
    · obtain ⟨frm', under'⟩ := base.descend c ⟨frm, under⟩ upTo entered kept notJumped
      exact ⟨.inl frm', under'⟩
    · exact ⟨.inl (liqM_descend callsBack runs scopeM mgr entryM c kept notJumped),
        fun x hx => under x (c.child_mem kept x hx)⟩
  returned := by
    rintro F i c ⟨frm | rfl, under⟩ upTo kept notJumped exits
    · exact base.returned c ⟨frm, under⟩ upTo kept notJumped exits
    · exact scope_returned resp scopeM c kept exits
  callSeen := by
    rintro F i c ⟨frm | rfl, under⟩ upTo entered resumed
    · exact base.callSeen c ⟨frm, under⟩ upTo entered resumed
    · exact seenCall _ _ _ entered

/-- **`MintNamed` over the frames below `U` the mint carry examines**, in a block after
`max freshAt posmFreshAt`: a plain step of the position manager keeps it (`mintFirst3_posmNext`,
`filedOther_posmNext`; a stranger's callback keeps both books), any other frame keeps the position
manager's words. Below `U` no kept call runs a request shell. -/
theorem namedCarry {hist : History} {freshAt posmFreshAt readAt : Nat} {read : World} {t : U256} {p : Pos}
    (ctx : MintCtx hist freshAt posmFreshAt readAt read t p) {blk : Block.Run hist.cfg}
    (member : blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1)) {U : List Item}
    (runs : PosmCodeRunsIn (blockDid blk)) (callsBack : ManagerCallsBackToUnlocker (blockDid blk))
    (noShell : ∀ made inside after, Item.call made inside after ∈ U → succeeded made.result = true →
      ¬ ShellCall made.message.context) :
    SpineCarry (fun F => MintFrm (blockDid blk) F ∧ Under U F) MintJumped (MintNamed hist t p)
      (fun _ => True) := by
  constructor
  case instruction =>
      intros
      trivial
  case next =>
      intro F i c frm upTo
      have inv : MintNamed hist t p c.r.state.world :=
        upTo i (Nat.le_refl i) ⟨c.r, c.out, .next c.stepped c.rest⟩ c.onSpine
      by_cases recipient : F.start.context.recipient = Posm.addr
      · by_cases callback : entrySelector F = selCallbackEntry
        · exact mintNamed_respect hist t p _ _ (frm.1.strangerCallback_books recipient callback c) inv
        · rcases inv with first | other
          · exact .inl (mintFirst3_posmNext ctx member c frm.1 recipient callback first)
          · exact .inr (filedOther_posmNext ctx member c frm.1 recipient callback other)
      · exact inv.of_posm (scope_next_posmOther frm.1.scope recipient c)
  case halt =>
      intro F i c frm upTo
      exact scope_halt (mintNamed_respect hist t p) frm.1.scope c
        (upTo i (Nat.le_refl i) ⟨c.r, c.out, .halt c.stepped⟩ c.onSpine)
  case callDone =>
      intro F i c frm upTo
      exact ⟨(scope_callDone (mintNamed_respect hist t p) frm.1.scope c
        (upTo i (Nat.le_refl i) ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩ c.onSpine)).1,
        trivial⟩
  case enter =>
      intro F i c frm upTo
      exact scope_enter (mintNamed_respect hist t p) frm.1.scope c (upTo i (Nat.le_refl i) c.node c.onSpine)
  case rollback =>
      intro F i c _ upTo failed
      exact c.rollback_of_words (readsWords_of_respect (mintNamed_respect hist t p)) failed
        (upTo i (Nat.le_refl i) c.node c.onSpine)
  case jumped =>
      intro F made inside after frm mem jump kept _
      exact absurd jump (noShell _ _ _ (frm.2 _ mem) kept)
  case descend =>
      intro F i c frm _ _ kept notJumped
      exact ⟨frm.1.descend runs callsBack c kept notJumped, fun x hx => frm.2 x (c.child_mem kept x hx)⟩
  case returned =>
      intro F i c frm _ kept _ exits
      exact scope_returned (mintNamed_respect hist t p) frm.1.scope c kept exits
  case callSeen =>
      intros
      trivial

/-- **A plain step of the manager's frame of a liquidity call naming another position keeps `p`'s
words**: a store to one of them is made by a frame naming `p` (`positionStoresOwned`). -/
theorem liqM_posWords {L : List Item} {p : Pos} (apart : ManagerApartIn L p) {A : Frame.Run.Node} {i : Nat}
    (c : RanAt A i) (scopeM : ScopeFrame L c.childNode) (mgr : c.childNode.start.context.recipient = manager)
    (finished : Frame.rawFinished c.childNode.exit = true) (ne : positionNamed c.made ≠ p) {k : Nat}
    (n : NextAt c.childNode k) : PosWordsAs p n.r.state.world n.state.world := by
  let node : Frame.Run.Node := ⟨n.r, n.out, .next n.stepped n.rest⟩
  have member : node ∈ Frame.Run.spine c.childNode.run := List.mem_of_getElem? n.onSpine
  intro m lt
  by_cases hs : n.r.context.code.getOp n.r.pc = some (.next (.plain .sstore)) ∧
      n.r.state.stack.headD 0 = (hashSlot (positionPre p) m).toU256
  · exfalso
    have isStore : Blanc.Lift.IsSStoreNode node := ⟨hs.1, _, _, rfl⟩
    have key : (Blanc.Lift.SStoreKey node).toNat = hashSlot (positionPre p) m := by
      have key' : Blanc.Lift.SStoreKey node = (hashSlot (positionPre p) m).toU256 := hs.2
      rw [key']
      exact U256.toNat_toU256_of_lt (Nat.mod_lt _ (by decide))
    have frame : ManagerFrame c.childNode := ⟨beq_iff_eq.mpr mgr, scopeM.facts.executes mgr,
      scopeM.facts.entered, scopeM.facts.noStateGas⟩
    have sized := scopeM.facts.frameSized_core
    obtain ⟨-, pos⟩ := positionStoresOwned c.childNode frame finished sized p m node member isStore lt key
      (apart c.childNode scopeM.listed frame finished sized)
    exact ne ((positionNamed_eq_liquidityPos (made := c.made) (F := c.childNode)
      (Frame.enter_run_context c.entered).symm).trans pos)
  · unfold sload
    exact congrArg U256.toNat (Blanc.Lift.next_sload_eq (.inl (scopeM.managerCoded member))
      n.stepped fun op _ eq => hs ⟨op, eq⟩)

/-! ## The crossing -/

/-- **Route Y's `modifyLiquidity` crossing** (`actRan`'s premise `liqCross`, in a block after
`max freshAt posmFreshAt`): outside the window, a kept `modifyLiquidity` call of an action frame `A`
to the manager carries the mint invariant to where it returns. A call naming another position
crosses by the mint carry extended with the manager's frame. A call naming `p`: if it removes all
of `p`'s liquidity, `p` is empty where it returns (`BurnRemovesIn`); otherwise `CallRecordAt` gives
`MintNamed` where it is made, carried over the manager's frame (`namedCarry`), and a nonzero
liquidity where it returns has a nonzero tick spacing (`zeroSpacing`). -/
theorem liqCross_of {hist : History} {freshAt posmFreshAt readAt : Nat} {read : World} {t : U256} {p : Pos}
    (ctx : MintCtx hist freshAt posmFreshAt readAt read t p) {blk : Block.Run hist.cfg}
    (member : blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1)) {A : Frame.Run.Node}
    (scope : ScopeFrame (blockDid blk) A) (recipient : A.start.context.recipient = Posm.addr)
    (runs : PosmCodeRunsIn (blockDid blk)) (callsBack : ManagerCallsBackToUnlocker (blockDid blk))
    (apartM : ManagerApartIn (blockDid blk) p)
    (carry : SpineCarry (fun F => MintFrm (blockDid blk) F ∧ Under (everywhere (did A.run)) F) MintJumped
      (MintInv hist t p) (MintSeen hist t p))
    (removes : BurnRemovesIn hist A) (noCollision : NoSlotCollision hist p.readPre.toFinset)
    (noShell : ∀ made inside after, Item.call made inside after ∈ everywhere (did A.run) →
      succeeded made.result = true → ¬ ShellCall made.message.context)
    (finished : Frame.rawFinished A.exit = true) (record : CallRecordAt A t)
    (ownIn : ∀ x ∈ ownHashes A, x ∈ posmHashed hist)
    (zeroSpacing : ∀ {i : Nat} (c : RanAt A i), succeeded c.made.result = true →
      c.f.message.context.recipient = manager → p.key.tickSpacing.val = 0 →
      positionLiquidity c.state.world p = 0)
    {i : Nat} (c : RanAt A i) (upTo : ActUpTo hist t p A i) (win : ¬ InWindow A t p i)
    (kept : succeeded c.made.result = true) (toMgr : c.f.message.context.recipient = manager)
    (sel : calldataSelector c.f.message.context.calldata = selModifyLiquidity) :
    MintInv hist t p c.state.world := by
  have ctxChild : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
  have scopeM : ScopeFrame (blockDid blk) c.childNode := scope.child runs c kept
  have mgr : c.childNode.start.context.recipient = manager := by
    change c.cr.context.recipient = _
    rw [ctxChild]
    exact toMgr
  have entryM : entrySelector c.childNode = selModifyLiquidity := by
    change calldataSelector c.cr.context.calldata = _
    rw [ctxChild]
    exact sel
  have finM : Frame.rawFinished c.childNode.exit = true :=
    Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept)
  have underM : Under (everywhere (did A.run)) c.childNode := fun x hx => c.child_mem kept x hx
  have notPosm : c.childNode.start.context.recipient ≠ Posm.addr := by
    rw [mgr]
    exact CarryFrm.manager_ne_posm
  by_cases q : positionNamed c.made = p
  · by_cases sp0 : p.key.tickSpacing.val = 0
    · exact fun nz => absurd (zeroSpacing c kept toMgr sp0) nz
    have saltU : (calldataWord c.f.message.context.calldata 8).toU256 = t := by
      have e := congrArg Pos.salt q
      rw [ctx.salt] at e
      exact e
    have salt : calldataWord c.f.message.context.calldata 8 = t.toNat := by
      rw [← saltU, U256.toNat_toU256_of_lt]
      unfold calldataWord
      exact U256.toNat_lt _
    rcases record finished c.node c.node_mem _ c.nodeSpawn toMgr sel salt c.made rfl with
      ⟨owner, hashed, named⟩ | delta
    · have start : MintNamed hist t p c.r.state.world := by
        rw [q] at named
        rcases named with pos | other
        · exact .inl ⟨owner, pos, ownIn _ hashed⟩
        · exact .inr other
      have carry2 := extendCarry (namedCarry ctx member runs callsBack noShell)
        (mintNamed_respect hist t p) (fun _ => trivial) (fun _ _ _ _ => trivial) runs callsBack noShell
        scopeM mgr entryM
        (fun d upTo => (upTo _ (Nat.le_refl _) _ d.onSpine).of_posm (scope_next_posmOther scopeM notPosm d))
      obtain ⟨-, exits, -⟩ := carry2.frame c.childNode ⟨.inr rfl, underM⟩
        (scope_enter (mintNamed_respect hist t p) scope c start)
      exact (scope_returned (mintNamed_respect hist t p) scope c kept fun e raw => exits e raw finM).mintInv
        fun _ => sp0
    · intro nz
      have caller := posm_spawn_caller (scope.posmFrame recipient) c.node_mem c.nodeSpawn toMgr
      have empty := removes c kept toMgr caller sel (by rw [q]; exact noCollision) delta
      rw [q] at empty
      exact absurd empty nz
  · have inv : MintInv hist t p c.r.state.world :=
      (upTo i (Nat.le_refl i) c.node c.onSpine).resolve_right win
    have carry1 := extendCarry carry (mintInv_respect hist t p)
      (fun _ => trivial) (fun _ _ _ h _ _ => h) runs callsBack noShell scopeM mgr entryM
      (fun d upTo => (upTo _ (Nat.le_refl _) _ d.onSpine).of_words (scope_next_posmOther scopeM notPosm d)
        (liqM_posWords apartM c scopeM mgr finM q d))
    obtain ⟨-, exits, -⟩ := carry1.frame c.childNode ⟨.inr rfl, underM⟩
      (scope_enter (mintInv_respect hist t p) scope c inv)
    exact scope_returned (mintInv_respect hist t p) scope c kept fun e raw => exits e raw finM

/-- **Route Y over one action frame, with its crossing** (`actionMint` with `liqCross_of`), in a
block after `max freshAt posmFreshAt`: entered where the invariant holds, an action frame of the
scope carries it to its finished exit. -/
theorem actionMint_of {hist : History} {freshAt posmFreshAt readAt : Nat} {read : World} {t : U256}
    {p : Pos} (ctx : MintCtx hist freshAt posmFreshAt readAt read t p) {blk : Block.Run hist.cfg}
    (member : blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1)) {A : Frame.Run.Node}
    (h : ActHyps hist read t p A) (scope : ScopeFrame (blockDid blk) A)
    (recipient : A.start.context.recipient = Posm.addr)
    (entry : entrySelector A = selModifyLiquiditiesWithoutUnlock ∨ entrySelector A = selCallbackEntry)
    (runs : PosmCodeRunsIn (blockDid blk)) (callsBack : ManagerCallsBackToUnlocker (blockDid blk))
    (apartM : ManagerApartIn (blockDid blk) p)
    (carry : SpineCarry (fun F => MintFrm (blockDid blk) F ∧ Under (everywhere (did A.run)) F) MintJumped
      (MintInv hist t p) (MintSeen hist t p))
    (removes : BurnRemovesIn hist A) (noCollision : NoSlotCollision hist p.readPre.toFinset)
    (noShell : ∀ made inside after, Item.call made inside after ∈ everywhere (did A.run) →
      succeeded made.result = true → ¬ ShellCall made.message.context)
    (record : CallRecordAt A t)
    (zeroSpacing : ∀ {i : Nat} (c : RanAt A i), succeeded c.made.result = true →
      c.f.message.context.recipient = manager → p.key.tickSpacing.val = 0 →
      positionLiquidity c.state.world p = 0)
    (start : MintInv hist t p A.start.state.world) :
    ∀ e, A.exit = .ok e → MintInv hist t p e.state.world :=
  actionMint h scope recipient entry runs carry removes noCollision noShell
    (fun c upTo win kept toMgr sel => liqCross_of ctx member scope recipient runs callsBack apartM carry
      removes noCollision noShell h.finished record h.ownIn zeroSpacing c upTo win kept toMgr sel)
    start

end Blanc.V4.Proof

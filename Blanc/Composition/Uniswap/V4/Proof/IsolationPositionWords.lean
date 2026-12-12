import Blanc.Composition.Uniswap.V4.Proof.IsolationNextToken

/-!
# After a request's liquidity call, the manager keeps the position's words (WP5, third conjunct)

Goal `blanc-uniswap-line-v1`, WP5 (request isolation): the carry of the fees-afresh conjunct from
the world the action frame resumes in after its liquidity call `c` (`c.state.world`) to the
request's end. A position `p` the position manager owns has its three words in the manager's
storage (liquidity, the two fee snapshots) changed only by a frame of the manager running
`modifyLiquidity` sent by the position manager (F2, `positionStoresOwned`, under the manager's hash
premise). After `c`:

* the action frame sends no second `modifyLiquidity` (`once`, the shape of WSL's
  `LiquidityCallRequest.request_modifyOnce`), and its kept calls run frames the untouched carry
  walks (`callback_child_quiet`), below which the position manager sends no `modifyLiquidity`
  (`untouchedCarry`);
* so every frame there that finishes keeps `p`'s words (`wordsCarry`).

* `RanAt.resumed`: the node the caller resumes at after a call, whose spine is the rest of the
  caller's spine (`RanAt.resumed_drop`);
* `TailHyps`, `wordsCarry`: the carry over the frames walked and the rest of a frame after a call;
* `tail_posWords`: the words at a frame's finished exit are as where it resumed after the call;
* `callback_posWords_after`: the callback frame's case.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **The manager's three words of position `p`** (liquidity, the two fee snapshots) read in `w` as
in `ref`. -/
def PosWordsAs (p : Pos) (ref w : World) : Prop :=
  ∀ j < 3, sload manager w (hashSlot (positionPre p) j) = sload manager ref (hashSlot (positionPre p) j)

/-- **The manager's hash premise for position `p`**, for the finished frames of the manager `L`
lists (`CarryHyps.managerApart`'s form with `p` for the reading's position). -/
def ManagerApartIn (L : List Item) (p : Pos) : Prop :=
  ∀ F, Listed L F → ManagerFrame F → Frame.rawFinished F.exit = true → FrameSized F →
    PreApart (frameHashes F ++ namedPre F ++ p.readPre)

/-- The node a call's caller resumes at: the rest of the caller's spine. -/
def _root_.Blanc.Chain.CallView.RanAt.resumed {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) :
    Frame.Run.Node :=
  ⟨⟨c.pc, c.r.context, c.state⟩, c.out, c.rest⟩

/-- A node of the rest of the caller's spine has a spine that is the caller's, from beyond the
call. -/
theorem _root_.Blanc.Chain.CallView.RanAt.resumed_drop {A : Frame.Run.Node} {i : Nat} (c : RanAt A i)
    {F : Frame.Run.Node} (hF : F ∈ Frame.Run.spine c.resumed.run) :
    ∃ k, i < k ∧ Frame.Run.spine F.run = (Frame.Run.spine A.run).drop k := by
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp hF
  have tail := spine_drop A.run i c.node c.onSpine
  rw [Blanc.Lift.spine_of_parentNext_some (show c.node.parentNext = some c.resumed from rfl)] at tail
  have rest : Frame.Run.spine c.resumed.run = (Frame.Run.spine A.run).drop (i + 1) := by
    have := congrArg List.tail tail
    rw [List.tail_cons, List.tail_drop] at this
    exact this
  refine ⟨i + 1 + m, by omega, ?_⟩
  rw [spine_drop c.resumed.run m F hm, rest, List.drop_drop]

section
variable {A F : Frame.Run.Node} {k : Nat}

/-- A call of a node of the rest of `A`'s spine is a call of `A`. -/
def _root_.Blanc.Chain.CallView.RanAt.liftTo {j : Nat} (d : RanAt F j)
    (h : Frame.Run.spine F.run = (Frame.Run.spine A.run).drop k) : RanAt A (k + j) :=
  ⟨d.r, d.f, d.pending, d.pc, d.cr, d.raw, d.state, d.out, d.stepped, d.entered, d.child,
    d.returned, d.rest, by rw [← List.getElem?_drop, ← h]; exact d.onSpine⟩

/-- A plain step of a node of the rest of `A`'s spine is one of `A`. -/
def _root_.Blanc.Chain.CallView.NextAt.liftTo {j : Nat} (d : NextAt F j)
    (h : Frame.Run.spine F.run = (Frame.Run.spine A.run).drop k) : NextAt A (k + j) :=
  ⟨d.r, d.pc, d.state, d.out, d.stepped, d.rest, by rw [← List.getElem?_drop, ← h]; exact d.onSpine⟩

end

section
variable {L : List Item}

/-- **The frames the words carry walks below a lock holder `s`**: frames the untouched carry walks,
that finish, and that are no `modifyLiquidity` of the manager sent by the position manager. -/
structure WordsFrm (L : List Item) (s : Address) (F : Frame.Run.Node) : Prop where
  quiet : QuietFrm L s F
  finished : Frame.rawFinished F.exit = true
  notLiquidity : F.start.context.recipient = manager → entrySelector F = selModifyLiquidity →
    senderOf F ≠ Posm.addr

/-- **What the rest of a frame `A` after its call `c` gives the words carry**: `A` is a frame of the
scope; its plain steps beyond `c` keep `p`'s words; and every kept call beyond `c` runs a frame the
carry walks. -/
structure TailHyps (L : List Item) (s : Address) (p : Pos) {A : Frame.Run.Node} {i : Nat}
    (c : RanAt A i) : Prop where
  scope : ScopeFrame L A
  own : ∀ {k : Nat} (n : NextAt A k), i < k → PosWordsAs p n.r.state.world n.state.world
  child : ∀ {k : Nat} (d : RanAt A k), i < k → succeeded d.made.result = true →
    WordsFrm L s d.childNode

/-- A node of the spine of a node of the rest of `A`'s spine is a node of `A`'s spine. -/
private theorem tail_mem {A : Frame.Run.Node} {i : Nat} {c : RanAt A i} {F n : Frame.Run.Node}
    (hF : F ∈ Frame.Run.spine c.resumed.run) (hn : n ∈ Frame.Run.spine F.run) :
    n ∈ Frame.Run.spine A.run := by
  obtain ⟨k, -, h⟩ := c.resumed_drop hF
  rw [h] at hn
  exact List.mem_of_mem_drop hn

/-- The manager's code is in place at every node a walked frame or the rest of `A` runs. -/
private theorem coded_of {s : Address} {p : Pos} {A : Frame.Run.Node} {i : Nat} {c : RanAt A i}
    (tail : TailHyps L s p c) {F n : Frame.Run.Node}
    (frm : WordsFrm L s F ∨ F ∈ Frame.Run.spine c.resumed.run) (hn : n ∈ Frame.Run.spine F.run) :
    (n.start.state.world.state.get manager).code.size ≠ 0 := by
  rcases frm with frm | hF
  · exact frm.quiet.scope.managerCoded hn
  · exact tail.scope.managerCoded (tail_mem hF hn)

/-- **The words carry**: the frames walked and the rest of `A` after `c` keep `p`'s words. -/
theorem wordsCarry (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    {s : Address} (nonzero : s ≠ 0) {p : Pos} (owner : p.owner = Posm.addr)
    (apart : ManagerApartIn L p) (ref : World) {A : Frame.Run.Node} {i : Nat} {c : RanAt A i}
    (tail : TailHyps L s p c) :
    SpineCarry (fun F => WordsFrm L s F ∨ F ∈ Frame.Run.spine c.resumed.run) (fun _ => False)
      (PosWordsAs p ref) (fun _ => True) where
  instruction _ _ _ := trivial
  next := by
    intro F j d frm upTo
    let node : Frame.Run.Node := ⟨d.r, d.out, .next d.stepped d.rest⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? d.onSpine
    have inv : PosWordsAs p ref d.r.state.world := upTo j (Nat.le_refl j) node d.onSpine
    have ctx : d.r.context = F.start.context := spine_context F.run node member
    rcases frm with frm | hF
    · intro m lt
      by_cases mgr : F.start.context.recipient = manager
      · by_cases hs : d.r.context.code.getOp d.r.pc = some (.next (.plain .sstore)) ∧
            d.r.state.stack.headD 0 = (hashSlot (positionPre p) m).toU256
        · exfalso
          have isStore : Blanc.Lift.IsSStoreNode node := ⟨hs.1, _, _, rfl⟩
          have key : (Blanc.Lift.SStoreKey node).toNat = hashSlot (positionPre p) m := by
            have key' : Blanc.Lift.SStoreKey node = (hashSlot (positionPre p) m).toU256 := hs.2
            rw [key']
            exact U256.toNat_toU256_of_lt (Nat.mod_lt _ (by decide))
          have frame : ManagerFrame F := ⟨beq_iff_eq.mpr mgr, frm.quiet.scope.facts.executes mgr,
            frm.quiet.scope.facts.entered, frm.quiet.scope.facts.noStateGas⟩
          have sized := frm.quiet.scope.facts.frameSized_core
          obtain ⟨sel, pos⟩ := positionStoresOwned F frame frm.finished sized p m node member
            isStore lt key (apart F frm.quiet.scope.listed frame frm.finished sized)
          exact frm.notLiquidity mgr sel ((congrArg Pos.owner pos).trans owner)
        · unfold sload
          exact (congrArg U256.toNat (Blanc.Lift.next_sload_eq (.inl (frm.quiet.scope.managerCoded member))
            d.stepped fun op _ eq => hs ⟨op, eq⟩)).trans (inv m lt)
      · exact (d.sload_other (frm.quiet.scope.managerCoded member) (by rw [ctx]; exact mgr) _).trans
          (inv m lt)
    · obtain ⟨k, beyond, h⟩ := c.resumed_drop hF
      intro m lt
      exact ((tail.own (d.liftTo h) (by omega)) m lt).trans (inv m lt)
  halt := by
    intro F j d frm upTo e out finished
    let node : Frame.Run.Node := ⟨d.r, d.out, .halt d.stepped⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? d.onSpine
    have inv : PosWordsAs p ref d.r.state.world := upTo j (Nat.le_refl j) node d.onSpine
    have ctx : d.r.context = F.start.context := spine_context F.run node member
    have coded := coded_of tail frm member
    have safe : d.r.context.recipient ≠ manager ∨ d.r.getOp ≠ some (.halt .selfdestruct) := by
      by_cases mgr : F.start.context.recipient = manager
      · rcases frm with frm | hF
        · exact .inr (code_spine_safe (a := manager) (code := managerCode)
            frm.quiet.scope.facts.entered.pc frm.quiet.scope.facts.executes node member
            (by rw [ctx]; exact mgr)).1
        · have memA := tail_mem hF member
          exact .inr (code_spine_safe (a := manager) (code := managerCode)
            tail.scope.facts.entered.pc tail.scope.facts.executes node memA
            (by rw [ctx]; exact mgr)).1
      · exact .inl (by rw [ctx]; exact mgr)
    have storage := d.storage_kept (protected_of_code coded) safe e out finished
    intro m lt
    unfold sload
    rw [storage]
    exact inv m lt
  callDone := by
    intro F j d frm upTo
    let node : Frame.Run.Node := ⟨d.r, d.out, .callDone d.stepped d.entered d.returned d.rest⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? d.onSpine
    have inv : PosWordsAs p ref d.r.state.world := upTo j (Nat.le_refl j) node d.onSpine
    have keptM := d.kept.2 manager (.inr (coded_of tail frm member))
    exact ⟨fun m lt => (keptM.sload_eq _).trans (inv m lt), trivial⟩
  enter := by
    intro F j d frm upTo
    have inv : PosWordsAs p ref d.r.state.world := upTo j (Nat.le_refl j) d.node d.onSpine
    exact fun m lt => ((callRan_entry_words (n := d.node) rfl
      (coded_of tail frm d.node_mem)).1 _).trans (inv m lt)
  rollback := by
    intro F j d frm upTo failed
    have inv : PosWordsAs p ref d.r.state.world := upTo j (Nat.le_refl j) d.node d.onSpine
    obtain ⟨-, accounts⟩ := d.rollback_words failed
    intro m lt
    unfold sload
    rw [(accounts manager).1]
    exact inv m lt
  jumped _ _ jump := jump.elim
  descend := by
    intro F j d frm _ _ kept _
    rcases frm with frm | hF
    · have trueUpTo : SpineUpTo (fun _ => True) F j := fun _ _ _ _ => trivial
      have quiet := (untouchedCarry runs callsBack nonzero).descend d frm.quiet trueUpTo trivial kept
        (fun h => h)
      have seen := (untouchedCarry runs callsBack nonzero).callSeen d frm.quiet trueUpTo trivial trivial
      have ctxChild : d.cr.context = d.f.message.context := Frame.enter_run_context d.entered
      refine Or.inl ⟨quiet, Frame.finished_of_settlementCommits
        ((succeeded_bind_settle d.f d.raw).symm.trans kept), fun mgr sel sender => ?_⟩
      change d.cr.context.recipient = _ at mgr
      change calldataSelector d.cr.context.calldata = _ at sel
      change d.cr.context.caller = _ at sender
      rw [ctxChild] at mgr sel sender
      exact seen rfl mgr sel sender
    · obtain ⟨k, beyond, h⟩ := c.resumed_drop hF
      exact Or.inl (tail.child (d.liftTo h) (by omega) kept)
  returned := by
    intro F j d frm _ kept _ exits
    obtain ⟨e, rawEq, keptM⟩ := d.returned_kept (coded_of tail frm d.node_mem) kept
    exact fun m lt => (keptM.sload_eq _).trans (exits e rawEq m lt)
  callSeen _ _ _ _ _ := trivial

/-- **After a call, a frame's finished exit keeps `p`'s words as where it resumed**, given the
rest of the frame's `TailHyps`. -/
theorem tail_posWords (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    {s : Address} (nonzero : s ≠ 0) {p : Pos} (owner : p.owner = Posm.addr)
    (apart : ManagerApartIn L p) {A : Frame.Run.Node} {i : Nat} {c : RanAt A i}
    (tail : TailHyps L s p c) :
    ∀ e, A.exit = .ok e → Frame.rawFinished A.exit = true → PosWordsAs p c.state.world e.state.world := by
  intro e exit finished
  have same : c.resumed.exit = A.exit := (spine_exit_eq (F := A) (x := c.node) c.node_mem :)
  exact ((wordsCarry runs callsBack nonzero owner apart c.state.world tail).frame c.resumed
    (.inr (Blanc.Lift.spine_self_mem _)) (fun _ _ => rfl)).2.1 e (same.trans exit)
    (by rw [same]; exact finished)

/-- **The callback's rest gives `TailHyps`.** For an `unlockCallback` frame `A` of the position
manager in the scope, entered with `s ≠ 0` holding the lock, and its call `c` that is the only
`modifyLiquidity` its spine sends (`once`): its plain steps keep the manager's words (it does not
run as the manager), and its kept calls run frames the carry walks (`callback_child_quiet`; a
second `modifyLiquidity` would contradict `once`). -/
theorem callback_tailHyps (runs : PosmCodeRunsIn L) {s : Address} (nonzero : s ≠ 0) {p : Pos}
    {A : Frame.Run.Node} (scope : ScopeFrame L A) (recipient : A.start.context.recipient = Posm.addr)
    (entry : entrySelector A = selCallbackEntry) (held : locker (nodeWorldN A) = s) {i : Nat}
    (c : RanAt A i)
    (once : ∀ x ∈ Frame.Run.spine A.run, ∀ sp, nodeSpawn x = some sp →
      calldataSelector sp.child.message.context.calldata = selModifyLiquidity → x = c.node) :
    TailHyps L s p c where
  scope := scope
  own := by
    intro k n _ m _
    let node : Frame.Run.Node := ⟨n.r, n.out, .next n.stepped n.rest⟩
    have member : node ∈ Frame.Run.spine A.run := List.mem_of_getElem? n.onSpine
    have ctx : n.r.context = A.start.context := spine_context A.run node member
    exact n.sload_other (scope.managerCoded member)
      (by rw [ctx, recipient]; exact CarryFrm.manager_ne_posm.symm) _
  child := by
    intro k d beyond kept
    have ctxChild : d.cr.context = d.f.message.context := Frame.enter_run_context d.entered
    refine ⟨callback_child_quiet runs nonzero scope recipient entry held d kept,
      Frame.finished_of_settlementCommits ((succeeded_bind_settle d.f d.raw).symm.trans kept),
      fun _ sel _ => ?_⟩
    change calldataSelector d.cr.context.calldata = _ at sel
    rw [ctxChild] at sel
    have same := once d.node d.node_mem _ d.nodeSpawn sel
    have atC : (Frame.Run.spine A.run)[i]? = some d.node := by rw [same]; exact c.onSpine
    have := spine_index_unique A.run d.onSpine atC
    omega

/-- **After the callback's liquidity call, the callback's finished exit keeps `p`'s words** as
where the callback resumed after the call. -/
theorem callback_posWords_after (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    {s : Address} (nonzero : s ≠ 0) {p : Pos} (owner : p.owner = Posm.addr)
    (apart : ManagerApartIn L p) {A : Frame.Run.Node} (scope : ScopeFrame L A)
    (recipient : A.start.context.recipient = Posm.addr) (entry : entrySelector A = selCallbackEntry)
    (held : locker (nodeWorldN A) = s) {i : Nat} (c : RanAt A i)
    (once : ∀ x ∈ Frame.Run.spine A.run, ∀ sp, nodeSpawn x = some sp →
      calldataSelector sp.child.message.context.calldata = selModifyLiquidity → x = c.node) :
    ∀ e, A.exit = .ok e → Frame.rawFinished A.exit = true → PosWordsAs p c.state.world e.state.world :=
  tail_posWords runs callsBack nonzero owner apart
    (callback_tailHyps runs nonzero scope recipient entry held c once)

/-- **A call reached with no call before it is not beyond another call of the frame.** -/
theorem _root_.Blanc.Chain.CallView.RanAt.not_beyond_of_quietPrefix {A : Frame.Run.Node} {i k : Nat}
    (c : RanAt A i) (d : RanAt A k) (quiet : Blanc.Lift.QuietPrefix A d.node) : ¬ i < k := by
  intro beyond
  obtain ⟨pre, split, plain⟩ := quiet
  have dropK := spine_drop A.run k d.node d.onSpine
  rw [dropK] at split
  have preEq : pre = (Frame.Run.spine A.run).take k := by
    have := List.take_append_drop k (Frame.Run.spine A.run)
    exact (List.append_cancel_right (this.trans split.symm)).symm
  have inPre : c.node ∈ pre := by
    rw [preEq]
    exact List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_take_of_lt beyond]; exact c.onSpine⟩
  have call : IsCallNode c.node = true := rfl
  have := plain _ inPre
  rw [call, Bool.true_or] at this
  cases this

/-- **A frame of the manager that finishes keeps `p`'s words at a plain step**, unless it is a
`modifyLiquidity` sent by the position manager (F2, `positionStoresOwned`). -/
theorem manager_next_posWords {p : Pos} (owner : p.owner = Posm.addr)
    (apart : ManagerApartIn L p) {F : Frame.Run.Node} (scope : ScopeFrame L F)
    (mgr : F.start.context.recipient = manager) (finished : Frame.rawFinished F.exit = true)
    (notLiquidity : entrySelector F = selModifyLiquidity → senderOf F ≠ Posm.addr) {k : Nat}
    (n : NextAt F k) : PosWordsAs p n.r.state.world n.state.world := by
  let node : Frame.Run.Node := ⟨n.r, n.out, .next n.stepped n.rest⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? n.onSpine
  intro m lt
  by_cases hs : n.r.context.code.getOp n.r.pc = some (.next (.plain .sstore)) ∧
      n.r.state.stack.headD 0 = (hashSlot (positionPre p) m).toU256
  · exfalso
    have isStore : Blanc.Lift.IsSStoreNode node := ⟨hs.1, _, _, rfl⟩
    have key : (Blanc.Lift.SStoreKey node).toNat = hashSlot (positionPre p) m := by
      have key' : Blanc.Lift.SStoreKey node = (hashSlot (positionPre p) m).toU256 := hs.2
      rw [key']
      exact U256.toNat_toU256_of_lt (Nat.mod_lt _ (by decide))
    have frame : ManagerFrame F := ⟨beq_iff_eq.mpr mgr, scope.facts.executes mgr, scope.facts.entered,
      scope.facts.noStateGas⟩
    have sized := scope.facts.frameSized_core
    obtain ⟨sel, pos⟩ := positionStoresOwned F frame finished sized p m node member isStore lt key
      (apart F scope.listed frame finished sized)
    exact notLiquidity sel ((congrArg Pos.owner pos).trans owner)
  · unfold sload
    exact congrArg U256.toNat (Blanc.Lift.next_sload_eq (.inl (scope.managerCoded member))
      n.stepped fun op _ eq => hs ⟨op, eq⟩)

/-- **The manager's `unlock` frame's rest after the callback gives `TailHyps`**: its plain steps
keep `p`'s words (it is no `modifyLiquidity`), and it makes no call after the callback
(`unlock_call_quietPrefix`). -/
theorem unlock_tailHyps {s : Address} {p : Pos} (owner : p.owner = Posm.addr)
    (apart : ManagerApartIn L p) {M : Frame.Run.Node} (scope : ScopeFrame L M)
    (mgr : M.start.context.recipient = manager) (entry : entrySelector M = selUnlockSent)
    (finished : Frame.rawFinished M.exit = true) {j : Nat} (cb : RanAt M j) : TailHyps L s p cb where
  scope := scope
  own n _ := manager_next_posWords owner apart scope mgr finished
    (fun sel => absurd (entry.symm.trans sel) (by decide +kernel)) n
  child d beyond _ := absurd beyond
    (cb.not_beyond_of_quietPrefix d (unlock_call_quietPrefix scope mgr entry finished d))

/-- **A `modifyLiquidities` frame's rest after its call gives `TailHyps`**: it does not run as the
manager, and its one call is its first (`RanAt.modifyFirstCall`). -/
theorem modify_tailHyps {s : Address} {p : Pos} {R : Frame.Run.Node} (scope : ScopeFrame L R)
    (recipient : R.start.context.recipient = Posm.addr) (entry : entrySelector R = selModifyLiquidities)
    {i : Nat} (u : RanAt R i) : TailHyps L s p u where
  scope := scope
  own := by
    intro k n _ m _
    let node : Frame.Run.Node := ⟨n.r, n.out, .next n.stepped n.rest⟩
    have member : node ∈ Frame.Run.spine R.run := List.mem_of_getElem? n.onSpine
    have ctx : n.r.context = R.start.context := spine_context R.run node member
    exact n.sload_other (scope.managerCoded member)
      (by rw [ctx, recipient]; exact CarryFrm.manager_ne_posm.symm) _
  child d beyond _ := absurd beyond (u.not_beyond_of_quietPrefix d (d.modifyFirstCall scope recipient entry).1)

/-- **After a `modifyLiquidities` request's liquidity call, the request's finished exit keeps `p`'s
words** as where the callback resumed after the call. For a `modifyLiquidities` frame `R` of the
position manager in the scope, sent by a nonzero sender, its kept call `u` (the manager's
`unlock`), the manager's kept call `cb` back to the position manager with `unlockCallback`, and the
callback's call `c`, its only `modifyLiquidity` (`once`): at `R`'s finished exit, `p`'s three words
in the manager read as at `c.state.world`. -/
theorem request_posWords_after (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    {p : Pos} (owner : p.owner = Posm.addr) (apart : ManagerApartIn L p) {R : Frame.Run.Node}
    (scopeR : ScopeFrame L R) (recipientR : R.start.context.recipient = Posm.addr)
    (entryR : entrySelector R = selModifyLiquidities) (nonzero : senderOf R ≠ 0) {i : Nat}
    (u : RanAt R i) (keptU : succeeded u.made.result = true) {j : Nat} (cb : RanAt u.childNode j)
    (keptCb : succeeded cb.made.result = true) (toPosm : cb.f.message.context.recipient = Posm.addr)
    (entryF : calldataSelector cb.f.message.context.calldata = selCallbackEntry) {k : Nat}
    (c : RanAt cb.childNode k)
    (once : ∀ x ∈ Frame.Run.spine cb.childNode.run, ∀ sp, nodeSpawn x = some sp →
      calldataSelector sp.child.message.context.calldata = selModifyLiquidity → x = c.node) :
    ∀ e, R.exit = .ok e → Frame.rawFinished R.exit = true → PosWordsAs p c.state.world e.state.world := by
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
  have entryM : entrySelector u.childNode = selUnlockSent := by
    change calldataSelector u.cr.context.calldata = _
    rw [ctxM]
    exact first.2.2
  have scopeF := scopeM.child runs cb keptCb
  have ctxF : cb.cr.context = cb.f.message.context := Frame.enter_run_context cb.entered
  have heldU : locker (nodeWorldN u.node) = senderOf R :=
    modify_unlockCalls entryR frameR scopeR.facts.frameSized_core u.node _ u.node_mem u.nodeSpawn
  have heldM : locker (nodeWorldN cb.node) = senderOf R := by
    have kept := (scope_lock posmFrameRules runs u.childNode scopeM).2.2 otherM cb.node cb.node_mem
    exact kept.trans ((u.locker_entered scopeR).trans heldU)
  have heldF : locker (nodeWorldN cb.childNode) = senderOf R := (cb.locker_entered scopeM).trans heldM
  have inF := callback_posWords_after runs callsBack nonzero owner apart scopeF
    (by change cb.cr.context.recipient = _; rw [ctxF]; exact toPosm)
    (by change calldataSelector cb.cr.context.calldata = _; rw [ctxF]; exact entryF) heldF c once
  obtain ⟨eF, rawF, keptF⟩ := cb.returned_kept (scopeM.managerCoded cb.node_mem) keptCb
  have finF : Frame.rawFinished cb.childNode.exit = true :=
    Frame.finished_of_settlementCommits ((succeeded_bind_settle cb.f cb.raw).symm.trans keptCb)
  have atCb : PosWordsAs p c.state.world cb.state.world := fun m lt =>
    (keptF.sload_eq _).trans (inF eF rawF finF m lt)
  have inM := tail_posWords (s := senderOf R) runs callsBack nonzero owner apart
    (unlock_tailHyps owner apart scopeM mgrM entryM finM cb)
  obtain ⟨eM, rawM, keptM⟩ := u.returned_kept (scopeR.managerCoded u.node_mem) keptU
  have atU : PosWordsAs p c.state.world u.state.world := fun m lt =>
    (keptM.sload_eq _).trans ((inM eM rawM finM m lt).trans (atCb m lt))
  have inR := tail_posWords (s := senderOf R) runs callsBack nonzero owner apart
    (modify_tailHyps scopeR recipientR entryR u)
  exact fun e exit finished m lt => (inR e exit finished m lt).trans (atU m lt)

/-- **The kept calls of a `modifyLiquiditiesWithoutUnlock` frame run frames the untouched carry
walks**, for its nonzero sender (the twin of `callback_child_quiet`): the frame calls out only while
its sender holds the lock (`withoutUnlock_heldCalls`), sends no `unlock` (`handlersSendNoUnlock`)
and no `DELEGATECALL` (only `multicall` does). -/
theorem withoutUnlock_child_quiet (runs : PosmCodeRunsIn L) {R : Frame.Run.Node}
    (scope : ScopeFrame L R) (recipient : R.start.context.recipient = Posm.addr)
    (entry : entrySelector R = selModifyLiquiditiesWithoutUnlock) (nonzero : senderOf R ≠ 0)
    {i : Nat} (c : RanAt R i) (kept : succeeded c.made.result = true) :
    QuietFrm L (senderOf R) c.childNode := by
  have frame := scope.posmFrame recipient
  have member := c.node_mem
  have ctxChild : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
  have ctxP : c.r.context = R.start.context := spine_context R.run c.node member
  have noGas : c.r.context.block.rules.stateGas = none := by rw [ctxP]; exact scope.facts.noStateGas
  obtain ⟨op, hop, route⟩ := step_spawn_callerRoute c.stepped noGas
  rw [ctxP] at route
  have sender : c.f.message.context.caller = Posm.addr := by
    rcases route with callerEq | ⟨hd, -, -⟩
    · exact callerEq.trans recipient
    · subst hd
      have multi := (Blanc.Lift.UniswapV4.PositionManager.DelegateSite.delegatecall_entrySelector
        frame.code scope.facts.entered.pc scope.facts.entered.stack member hop).2
      exact absurd (entry.symm.trans multi) (by decide +kernel)
  have lockKept := lockKept_of_callsRestoreBy scope.posmCodedStart
    (scope_lock posmFrameRules runs R scope).2.1
  have lockedAt : locker (nodeWorldN c.node) = senderOf R :=
    withoutUnlock_heldCalls entry frame scope.facts.frameSized_core lockKept c.node _ member c.nodeSpawn
  have entered : locker (nodeWorldN c.childNode) = senderOf R := (c.locker_entered scope).trans lockedAt
  have senderC : senderOf c.childNode = Posm.addr := by
    change c.cr.context.caller = _
    rw [ctxChild]
    exact sender
  refine ⟨scope.child runs c kept, entered, ?_, fun _ _ => by rw [senderC]; exact CarryFrm.manager_ne_posm.symm,
    fun _ fromManager => absurd (senderC.symm.trans fromManager) CarryFrm.manager_ne_posm.symm,
    fun toManager sel _ => ?_⟩
  · change ¬ ShellCall c.cr.context
    rw [ctxChild]
    exact c.not_shell runs scope kept (by
      change locker c.cr.state.world ≠ 0
      rw [show locker c.cr.state.world = senderOf R from entered]
      exact nonzero)
  · have toManager' : c.f.message.context.recipient = manager := by
      rw [← ctxChild]
      exact toManager
    have sel' : calldataSelector c.f.message.context.calldata = selUnlockSent := by
      rw [← ctxChild]
      exact sel
    exact handlersSendNoUnlock R (.inl entry) frame (allStaticProtectedKept R)
      scope.facts.frameSized_core c.node _ member c.nodeSpawn toManager' sel'

/-- **After a `modifyLiquiditiesWithoutUnlock` request's liquidity call, the request's finished exit
keeps `p`'s words** as where it resumed after the call. For such a frame `R` of the position manager
in the scope, sent by a nonzero sender, and its call `c`, its only `modifyLiquidity` (`once`). -/
theorem withoutUnlock_posWords_after (runs : PosmCodeRunsIn L)
    (callsBack : ManagerCallsBackToUnlocker L) {p : Pos} (owner : p.owner = Posm.addr)
    (apart : ManagerApartIn L p) {R : Frame.Run.Node} (scope : ScopeFrame L R)
    (recipient : R.start.context.recipient = Posm.addr)
    (entry : entrySelector R = selModifyLiquiditiesWithoutUnlock) (nonzero : senderOf R ≠ 0)
    {i : Nat} (c : RanAt R i)
    (once : ∀ x ∈ Frame.Run.spine R.run, ∀ sp, nodeSpawn x = some sp →
      calldataSelector sp.child.message.context.calldata = selModifyLiquidity → x = c.node) :
    ∀ e, R.exit = .ok e → Frame.rawFinished R.exit = true → PosWordsAs p c.state.world e.state.world := by
  refine tail_posWords (s := senderOf R) runs callsBack nonzero owner apart
    { scope := scope, own := ?_, child := ?_ }
  · intro k n _ m _
    let node : Frame.Run.Node := ⟨n.r, n.out, .next n.stepped n.rest⟩
    have member : node ∈ Frame.Run.spine R.run := List.mem_of_getElem? n.onSpine
    have ctx : n.r.context = R.start.context := spine_context R.run node member
    exact n.sload_other (scope.managerCoded member)
      (by rw [ctx, recipient]; exact CarryFrm.manager_ne_posm.symm) _
  · intro k d beyond kept
    have ctxChild : d.cr.context = d.f.message.context := Frame.enter_run_context d.entered
    refine ⟨withoutUnlock_child_quiet runs scope recipient entry nonzero d kept,
      Frame.finished_of_settlementCommits ((succeeded_bind_settle d.f d.raw).symm.trans kept),
      fun _ sel _ => ?_⟩
    change calldataSelector d.cr.context.calldata = _ at sel
    rw [ctxChild] at sel
    have same := once d.node d.node_mem _ d.nodeSpawn sel
    have atC : (Frame.Run.spine R.run)[i]? = some d.node := by rw [same]; exact c.onSpine
    have := spine_index_unique R.run d.onSpine atC
    omega

end

end Blanc.V4.Proof

import Blanc.Lift.UniswapV4.PoolManager.UnlockFlag
import Blanc.Composition.Uniswap.V4.Proof.IntegrityBlockCarry
import Blanc.Composition.Uniswap.V4.Proof.IsolationUntouched
import Blanc.Composition.Uniswap.V4.Proof.AsAskedSuccess

/-!
# The manager stays unlocked at every node of a walk entered unlocked (WP5, transfer guard, step 2)

Goal `blanc-uniswap-line-v1`, WP5 (request isolation), item (c), the transfer guard's step (2): the
per-node form of "the manager is unlocked wherever outside code runs in a request".

`unlockCarry` carries `Unlocked` (the manager's transient lock word is nonzero) along every finished
frame of the scope (`UnlockFrm`), at every node, at every kept call's return and at every finished
exit:

* a step of a frame not running as the manager keeps the manager's transient storage
  (`head_keeps`); a call that finished at entry, a call that did not commit, and a child's entry keep
  it (`DoneAt.kept`, `RanAt.rollback_words`, `callRan_entry_words`); a kept call returns its child's
  exit word (`RanAt.returned_kept`);
* a step of a manager frame stores no transient word at the lock slot: a finished manager frame
  entered unlocked is not `unlock` (`unlock_reverts_of_unlocked`), and no other entry writes the
  slot (`manager_tstore_ne_lock`, under the hash premise `ManagerConstApartIn`, which the headline's
  `ManagerSlotsApart` gives: `managerConstApart_of_block`).

So a finished frame of the scope entered unlocked is unlocked at every node of its spine
(`UnlockFrm.nodes`), which with `transfer_frameLocked` (the position manager's transfers store the
owner word only after a node where the manager is locked) refutes every owner-word store of a
transfer frame the walk enters (`UnlockFrm.transfer_noOwnerStore`, downstream).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **The hash premise the unlocked walk uses**: every finished manager frame the items `L` list
keeps its own preimages apart from the manager's transient constants. -/
def ManagerConstApartIn (L : List Item) : Prop :=
  ∀ F, Listed L F → ManagerFrame F → Frame.rawFinished F.exit = true → FrameSized F →
    PreApart (frameHashes F ++ constantPres)

theorem unlocked_of_transient_eq {w w' : World} (h : w'.transientStorage = w.transientStorage)
    (hunl : Unlocked w) : Unlocked w' := by
  unfold Unlocked tload at hunl ⊢
  rw [h]
  exact hunl

theorem unlocked_of_accountKept {w w' : World} (h : AccountKept manager w w') (hunl : Unlocked w) :
    Unlocked w' := by
  unfold Unlocked at hunl ⊢
  rw [h.tload_eq]
  exact hunl

/-- **A plain step of a manager frame that stores no transient word at the lock slot keeps the
manager unlocked.** -/
theorem _root_.Blanc.Chain.CallView.NextAt.unlocked_of_tstore_ne {F : Frame.Run.Node} {i : Nat}
    (c : NextAt F i) (hrec : c.r.context.recipient = manager)
    (ht : c.r.context.code.getOp c.r.pc = some (.next (.plain .tstore)) →
      c.r.state.stack.headD 0 ≠ Blanc.Lift.UniswapV4.PoolManager.unlockedSlotU256)
    (hunl : Unlocked c.r.state.world) : Unlocked c.state.world := by
  rcases c with ⟨r, pc', nextState, out, stepped, rest, onSpine⟩
  dsimp only at hrec ht hunl ⊢
  have hstep' := stepped
  unfold step at hstep'
  cases opEq : r.getOp with
  | none => rw [opEq] at hstep'; cases hstep'
  | some op =>
    rw [opEq] at hstep'
    cases op with
    | halt _ =>
      simp only [Except.map] at hstep'
      split at hstep' <;> cases hstep'
    | jump j =>
      have keeps := JumpOp.runCore_wk (R := fun _ τ => τ = r.state.world.transientStorage)
        r.pc r.context rfl j
      simp only [JumpOp.step] at hstep'
      split at hstep'
      · cases hstep'
      · rename_i p next he
        rw [he] at keeps
        cases hstep'
        exact unlocked_of_transient_eq keeps hunl
    | next n =>
      have hnxt := Except.ok.inj hstep'
      by_cases hmsg : ∃ mop, n = .message mop
      · obtain ⟨mop, rfl⟩ := hmsg
        let node : Frame.Run.Node := ⟨r, out, .next stepped rest⟩
        exact unlocked_of_transient_eq
          (parentNext_message_next_transient (n := node) (n' := ⟨⟨pc', r.context, nextState⟩, out, rest⟩)
            opEq rfl rfl) hunl
      · have hnrun : NextOp.Run r.context r.state n nextState := ⟨r.pc, pc', Or.inl hnxt⟩
        by_cases hts : n = .plain .tstore
        · subst hts
          obtain ⟨pc0, hpl⟩ := Blanc.Lift.nodeRun_plain (Blanc.Lift.NodeRun.of_nextOpRun hnrun)
          simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
            Frame.State.liftStore] at hpl
          split at hpl
          · cases hpl
          · rename_i m t hm
            obtain ⟨key, val, tail, -, -, hstk, -, -, _⟩ := TstoreRow.step_ok hm
            obtain ⟨_, _, _, _, hne, _⟩ := Blanc.Lift.step_tstore_world hstk hnrun
            have hneKey : Blanc.Lift.UniswapV4.PoolManager.unlockedSlotU256 ≠ key := by
              intro eq
              apply ht opEq
              change List.headD r.state.machine.stack 0 = _
              rw [hstk]
              exact eq.symm
            rw [Blanc.Lift.UniswapV4.PoolManager.v4_unlocked_eq_tload] at hunl ⊢
            rw [← hrec, hne _ hneKey, hrec]
            exact hunl
        · exact unlocked_of_transient_eq
            (Blanc.Lift.Keys.NextOp.Run.transient_eq (fun x hx => hmsg ⟨x, hx⟩) hts hnrun) hunl

/-- **A finished manager frame entered unlocked stores no transient word at the lock slot.** -/
theorem managerFrame_tstore_ne_of_unlocked {F : Frame.Run.Node} (frame : ManagerFrame F)
    (fin : Frame.rawFinished F.exit = true) (sized : F.start.context.calldata.length < 2 ^ 128)
    (apart : PreApart (frameHashes F ++ constantPres)) (start : Unlocked F.start.state.world) :
    ∀ w ∈ Frame.Run.spine F.run,
      w.start.context.code.getOp w.start.pc = some (.next (.plain .tstore)) →
        w.start.state.stack.headD 0 ≠ Blanc.Lift.UniswapV4.PoolManager.unlockedSlotU256 := by
  rcases F with ⟨r, raw, t⟩
  have hex : ∃ out st, raw = .ok (.finished out st) := by
    cases raw with
    | error _ => cases fin
    | ok ex =>
      cases ex with
      | finished out st => exact ⟨out, st, rfl⟩
      | reverted _ _ | halted _ _ => cases fin
  obtain ⟨out, st, rfl⟩ := hex
  have hcode : r.context.code = Blanc.Lift.UniswapV4.PoolManager.code :=
    frame.code.trans Blanc.Lift.UniswapV4.PoolManager.code_eq_managerCode.symm
  have hrec : r.context.recipient = manager := beq_iff_eq.mp frame.runsAs
  have hu : Blanc.Lift.UniswapV4.PoolManager.selectorOf r ≠ Nat.toU256 0x48c89491 := fun hsel =>
    Blanc.Lift.UniswapV4.PoolManager.unlock_reverts_of_unlocked hcode frame.entered.pc hrec
      frame.entered.stack frame.entered.memory sized hsel start rfl t
  exact Blanc.Lift.UniswapV4.PoolManager.manager_tstore_ne_lock hcode frame.entered.pc
    (show Blanc.Lift.Stops (.finished out st) from trivial) frame.entered.stack hu t apart

/-- **The frames of the unlocked walk**: finished frames of the scope. -/
structure UnlockFrm (L : List Item) (F : Frame.Run.Node) : Prop where
  scope : ScopeFrame L F
  finished : Frame.rawFinished F.exit = true

section
variable {L : List Item}

/-- The first node of a frame's spine is the frame. -/
theorem spine_zero_self (F : Frame.Run.Node) : (Frame.Run.spine F.run)[0]? = some F := by
  rcases F with ⟨r, out, run⟩
  exact spine_zero run

/-- The unlocked walk's plain step. -/
theorem unlockCarry_next (apartC : ManagerConstApartIn L) {F : Frame.Run.Node} {i : Nat}
    (c : NextAt F i) (frm : UnlockFrm L F) (upTo : SpineUpTo Unlocked F i) : Unlocked c.state.world := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have inv : Unlocked c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
  have ctx : c.r.context = F.start.context := spine_context F.run node member
  by_cases mgr : F.start.context.recipient = manager
  · have frame := frm.scope.managerFrame mgr
    have start : Unlocked F.start.state.world := upTo 0 (Nat.zero_le _) F (spine_zero_self F)
    have ht := managerFrame_tstore_ne_of_unlocked frame frm.finished frm.scope.facts.frameSized_core.1
      (apartC F frm.scope.listed frame frm.finished frm.scope.facts.frameSized_core) start node member
    exact c.unlocked_of_tstore_ne (by rw [ctx]; exact mgr) ht inv
  · have kept := head_keeps manager node (by change c.r.context.recipient ≠ manager; rw [ctx]; exact mgr)
      (protected_of_code (frm.scope.managerCoded member))
    unfold HeadKeeps at kept
    simp only [node, Frame.Run.Node.head] at kept
    exact unlocked_of_accountKept kept inv

/-- The unlocked walk's last instruction. -/
theorem unlockCarry_halt {F : Frame.Run.Node} {i : Nat} (c : HaltAt F i) (frm : UnlockFrm L F)
    (upTo : SpineUpTo Unlocked F i) (e : Frame.Exit) (out : c.out = .ok e)
    (finished : Frame.rawFinished c.out = true) : Unlocked e.state.world := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have inv : Unlocked c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
  rcases e with ⟨o, s⟩ | ⟨o, s⟩ | ⟨o, s⟩
  · have head : node.head = .halt (.ok (.finished o s)) := by
      show Frame.Run.Head.halt c.out = _
      rw [out]
    have safe : node.start.context.recipient = manager →
        node.start.getOp ≠ some (.halt .selfdestruct) := fun mgr =>
      (code_spine_safe (a := manager) (code := managerCode) frm.scope.facts.entered.pc
        frm.scope.facts.executes node member mgr).1
    exact unlocked_of_accountKept
      (finished_node_keeps_account (protected_of_code (frm.scope.managerCoded member)) safe head) inv
  · rw [out] at finished
    cases finished
  · rw [out] at finished
    cases finished

/-- **The unlocked walk**: `Unlocked` holds at every node, kept call's return and finished exit of
every finished frame of the scope entered unlocked, its kept children included. -/
theorem unlockCarry (runs : PosmCodeRunsIn L) (apartC : ManagerConstApartIn L) :
    SpineCarry (UnlockFrm L) (fun _ => False) Unlocked (fun _ => True) where
  instruction _ _ _ := trivial
  next c frm upTo := unlockCarry_next apartC c frm upTo
  halt c frm upTo e out finished := unlockCarry_halt c frm upTo e out finished
  callDone := by
    intro F i c frm upTo
    let node : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
    have inv : Unlocked c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
    have tr : c.state.world.transientStorage = c.r.state.world.transientStorage := (DoneAt.kept c).1
    exact ⟨unlocked_of_transient_eq tr inv, trivial⟩
  enter := by
    intro F i c frm upTo
    have inv : Unlocked c.r.state.world := upTo i (Nat.le_refl i) c.node c.onSpine
    have words := (callRan_entry_words (n := c.node) rfl (frm.scope.managerCoded c.node_mem)).2.1 unlockedSlot
    unfold Unlocked at inv ⊢
    rw [words]
    exact inv
  rollback := by
    intro F i c frm upTo failed
    have inv : Unlocked c.r.state.world := upTo i (Nat.le_refl i) c.node c.onSpine
    exact unlocked_of_transient_eq (c.rollback_words failed).1 inv
  jumped _ _ jump := jump.elim
  descend := by
    intro F i c frm _ _ kept _
    exact ⟨frm.scope.child runs c kept,
      Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept)⟩
  returned := by
    intro F i c frm upTo kept _ exits
    obtain ⟨e, rawEq, keptA⟩ := c.returned_kept (frm.scope.managerCoded c.node_mem) kept
    exact unlocked_of_accountKept keptA (exits e rawEq)
  callSeen _ _ _ _ _ := trivial

/-- **A finished frame of the scope entered unlocked is unlocked at every node of its spine.** -/
theorem UnlockFrm.nodes (runs : PosmCodeRunsIn L) (apartC : ManagerConstApartIn L) {F : Frame.Run.Node}
    (frm : UnlockFrm L F) (start : Unlocked F.start.state.world) :
    ∀ n ∈ Frame.Run.spine F.run, Unlocked (nodeWorldN n) :=
  ((unlockCarry runs apartC).frame F frm start).1

/-- **A kept call of a finished frame of the scope entered unlocked enters its child unlocked**, and
the child is a frame of the walk. -/
theorem UnlockFrm.child (runs : PosmCodeRunsIn L) (apartC : ManagerConstApartIn L) {F : Frame.Run.Node}
    (frm : UnlockFrm L F) (start : Unlocked F.start.state.world) {i : Nat} (c : RanAt F i)
    (kept : succeeded c.made.result = true) :
    UnlockFrm L c.childNode ∧ Unlocked c.childNode.start.state.world := by
  have carry := unlockCarry runs apartC
  have upTo : SpineUpTo Unlocked F i :=
    fun _ _ n hn => frm.nodes runs apartC start n (List.mem_of_getElem? hn)
  have entered := carry.enter c frm upTo
  exact ⟨carry.descend c frm upTo entered kept (fun h => h), entered⟩

end

/-- **The headline's manager hash premise gives the unlocked walk's**: every finished manager frame
of a block of the history keeps its preimages apart from the transient constants. -/
theorem managerConstApart_of_block {hist : History} {read : World} {t : U256}
    {block : Block.Run hist.cfg} (inHistory : block ∈ hist.runs) (apart : ManagerSlotsApart hist read t []) :
    ManagerConstApartIn (blockDid block) := by
  intro F listed frame finished sized
  unfold ManagerSlotsApart ManagerSlotsApartState managerPositionWords AccountSlotsApart at apart
  have hashed : ∀ b ∈ frameHashes F, b ∈ hist.runs.flatMap fun r => hashedBy manager (blockDid r) := by
    intro b member
    obtain ⟨node, inSpine, hashedAt⟩ := List.mem_filterMap.mp member
    rw [← managerHashed_eq]
    exact spine_hashes_mem_managerHashed inHistory listed frame.runsAs node inSpine b hashedAt
  apply hashSlotsApart_of_spacing apart.1 apart.2
  intro b member
  rcases List.mem_append.mp member with own | const
  · exact List.mem_append_left _ (List.mem_append_left _ (hashed b own))
  · exact List.mem_append_right _ (List.mem_append_right _ const)

end Blanc.V4.Proof

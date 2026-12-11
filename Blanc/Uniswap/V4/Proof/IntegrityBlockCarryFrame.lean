import Blanc.Chain.EtherHistoryCalls
import Blanc.Lift.UniswapV4.PositionManager.DelegateSite
import Blanc.Lift.UniswapV4.PoolManager.MulticallSelector
import Blanc.Uniswap.V4.Proof.IntegrityPosmStep
import Blanc.Uniswap.V4.Proof.IntegrityManagerSide
import Blanc.Uniswap.V4.Proof.OwedStatic
import Blanc.Uniswap.V4.Proof.WithdrawalJoinTx
import Blanc.Uniswap.V4.Proof.SolvencyCallCore
import Blanc.Uniswap.V4.Proof.IntegrityManagerSpan

/-!
# The block carry, frame by frame (C2, unit U4)

Goal `blanc-uniswap-line-v1`, C2 unit U4.
-/

namespace Blanc.Chain

open Jaune

/-- **Who sends a spawned child**: the spawning frame's own account, or, for a `DELEGATECALL`,
the spawning frame's sender, into the spawning frame's own account. -/
def SpawnCallerRoute (ctx : CallContext) (op : Jaune.MessageOp) (f : Frame) : Prop :=
  f.message.context.caller = ctx.recipient ∨
    (op = .delegatecall ∧ f.message.context.caller = ctx.caller ∧
      f.message.context.recipient = ctx.recipient)

private def OutcomeCallerRoute (ctx : CallContext) (op : Jaune.MessageOp) : MessageOp.Outcome → Prop
  | .done _ => True
  | .spawn f _ => SpawnCallerRoute ctx op f

private theorem callerRoute_outcome {ctx : CallContext} {op : Jaune.MessageOp}
    {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : Walk (fun _ => True) (OutcomeCallerRoute ctx op) x) :
    OutcomeCallerRoute ctx op (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error => trivial
  | ok o => exact h

private theorem prepareCall_callerRoute {ctx : CallContext} {op : Jaune.MessageOp} {s : Frame.State}
    {gas : Nat} {v : U256} {caller target addr : Address} {t stat : Bool}
    {i l j n : Nat} {code : ByteArray} {disabled : Bool}
    (hc : caller = ctx.recipient ∨ (op = .delegatecall ∧ caller = ctx.caller ∧ target = ctx.recipient)) :
    OutcomeCallerRoute ctx op
      (prepareCall.step ctx s gas v caller target addr t stat i l j n code disabled) := by
  unfold prepareCall.step
  split
  · apply callerRoute_outcome
    exact walkAny' fun _ => trivial
  · exact hc

private theorem prepareCreate_callerRoute {ctx : CallContext} {op : Jaune.MessageOp} {s : Frame.State}
    {v : U256} {target : Address} {i n : Nat} :
    OutcomeCallerRoute ctx op (prepareCreate.step ctx s v target i n) := by
  unfold prepareCreate.step
  apply callerRoute_outcome
  simp only [bind, Except.bind, pure, Except.pure, Except.assert, Frame.State.assertDynamic]
  repeat' split
  all_goals first
    | trivial
    | exact Or.inl rfl

local macro "caller_route_walk" : tactic => `(tactic| repeat' first
  | (with_reducible apply walkAny'; intro x; try (guard_hyp x : _ × _; rcases x with ⟨_, _⟩); try dsimp only)
  | (apply prepareCall_callerRoute; first
      | exact Or.inl rfl
      | exact Or.inr ⟨rfl, rfl, rfl⟩)
  | exact prepareCreate_callerRoute
  | simp only [pure, Except.pure, Walk.ok_iff, Walk.error_iff]
  | simp only [bind_ok'']
  | split
  | exact True.intro)

private theorem messageOp_callerRoute (ctx : CallContext) (s : Frame.State) (op : Jaune.MessageOp)
    (hn : ctx.block.rules.stateGas = none) :
    OutcomeCallerRoute ctx op (MessageOp.step ctx s op) := by
  cases op <;> simp only [MessageOp.step, hn]
  all_goals first
    | (apply callerRoute_outcome; caller_route_walk)
    | (split; apply callerRoute_outcome; caller_route_walk)

/-- **A spawned child's sender** is the spawning frame's account, or, at a `DELEGATECALL`, the
spawning frame's own sender, with the spawning frame's account as recipient. -/
theorem step_spawn_callerRoute {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn f p pc)) (hn : r.context.block.rules.stateGas = none) :
    ∃ op, r.getOp = some (.next (.message op)) ∧ SpawnCallerRoute r.context op f := by
  obtain ⟨op, hop, hspawn⟩ := spawn_opcode hs
  have hr := messageOp_callerRoute r.context r.state op hn
  rw [hspawn] at hr
  exact ⟨op, hop, hr⟩

end Blanc.Chain

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## The frames a list of items lists -/

/-- The deployed position manager's code is no EIP-7702 designator. -/
theorem Posm.code_not_designator : ¬ isValidDelegation Posm.code := by
  intro h
  have size : Posm.code.size = 23877 := by decide +kernel
  have len := h.1
  rw [size] at len
  cases len

/-- Every item of what frame `F` did is among `L`'s. -/
def Listed (L : List Item) (F : Frame.Run.Node) : Prop :=
  ∀ x ∈ everywhere (did F.run), x ∈ everywhere L

/-- **A frame in the scope of a list of items**: it has the manager's entry facts, the position
manager's code sits at its address where the frame starts, a frame running as the position manager
runs its code, and what the frame did is listed. -/
structure ScopeFrame (L : List Item) (F : Frame.Run.Node) : Prop where
  facts : FrameEntryFacts F
  posmStored : F.start.state.world.state.getCode Posm.addr = Posm.code
  posmExec : F.start.context.recipient = Posm.addr → F.start.context.code = Posm.code
  listed : Listed L F

namespace ScopeFrame

variable {L : List Item} {F : Frame.Run.Node}

/-- The position manager's code at every node of the frame's spine. -/
theorem posmAt (h : ScopeFrame L F) {n : Frame.Run.Node} (member : n ∈ Frame.Run.spine F.run) :
    n.start.state.world.state.getCode Posm.addr = Posm.code :=
  (spine_keep_code F.run Posm.code_size_ne h.posmStored).1 n member

/-- The position manager holds code at every node of the frame's spine. -/
theorem posmCoded (h : ScopeFrame L F) {n : Frame.Run.Node} (member : n ∈ Frame.Run.spine F.run) :
    (n.start.state.world.state.get Posm.addr).code.size ≠ 0 := by
  change (n.start.state.world.state.getCode Posm.addr).size ≠ 0
  rw [h.posmAt member]
  exact Posm.code_size_ne

/-- The manager holds code at every node of the frame's spine. -/
theorem managerCoded (h : ScopeFrame L F) {n : Frame.Run.Node} (member : n ∈ Frame.Run.spine F.run) :
    (n.start.state.world.state.get manager).code.size ≠ 0 :=
  h.facts.spineHasCode_core member

/-- The call item of a call on the frame's spine is listed. -/
theorem item_mem (h : ScopeFrame L F) {i : Nat} (c : RanAt F i) : c.item ∈ everywhere L :=
  h.listed _ c.item_mem

/-- **The scope is closed under kept calls**, given that every call `L` lists to the position
manager's address runs its code. -/
theorem child (h : ScopeFrame L F) (runs : PosmCodeRunsIn L) {i : Nat} (c : RanAt F i)
    (kept : succeeded c.made.result = true) : ScopeFrame L c.childNode := by
  have member := c.node_mem
  have ctx : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
  refine ⟨h.facts.childAt member c.child c.stepped c.entered, ?_, ?_, c.listed_child h.listed kept⟩
  · change (c.cr.state.world.state.get Posm.addr).code = Posm.code
    rw [(enter_code c.stepped (h.posmCoded member)).1 c.cr c.entered]
    exact h.posmAt member
  · intro recipient
    change c.cr.context.code = Posm.code
    rw [ctx]
    exact runs _ _ _ (h.item_mem c) (by change c.f.message.context.recipient = _; rw [← ctx]; exact recipient)

/-- A frame of the scope running as the position manager is a frame of it. -/
theorem posmFrame (h : ScopeFrame L F) (recipient : F.start.context.recipient = Posm.addr) :
    PosmFrame F :=
  ⟨beq_iff_eq.mpr recipient, h.posmExec recipient, h.facts.entered, h.facts.noStateGas⟩

end ScopeFrame

/-! ## The lock -/

/-- **The frame's calls return the lock as they found it**, from `CallsRestoreBy wordAddr`: the
position manager holds code, so no call of the frame is a creation at its address. -/
theorem lockKept_of_callsRestoreBy {F : Frame.Run.Node}
    (coded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0)
    (restores : CallsRestoreBy wordAddr Posm.addr Posm.lockSlot F) : LockKept F := by
  intro c member call n next
  have codedC := spine_coded coded c member
  unfold locker nodeWorldN
  rcases c with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd => cases next
  | next => cases call
  | callDone stepped entered returned rest =>
    exact restores _ member _ rfl (create_recipient_ne stepped codedC) n next
  | callRan stepped entered child returned rest =>
    exact restores _ member _ rfl (create_recipient_ne stepped codedC) n next

theorem ScopeFrame.posmCodedStart {L : List Item} {F : Frame.Run.Node} (h : ScopeFrame L F) :
    (F.start.state.world.state.get Posm.addr).code.size ≠ 0 := by
  change (F.start.state.world.state.getCode Posm.addr).size ≠ 0
  rw [h.posmStored]
  exact Posm.code_size_ne

/-- **The lock in the scope**: every frame of the scope returns the lock's holder as it found it,
so do its calls, and a frame not running as the position manager keeps the holder at every node
of its spine (`transient_restored_scoped`, with the frame rules' `lockRestored`). -/
theorem scope_lock {L : List Item} (rules : PosmFrameRules) (runs : PosmCodeRunsIn L) :
    ∀ F : Frame.Run.Node, ScopeFrame L F →
      RestoresBy wordAddr Posm.addr Posm.lockSlot F ∧ CallsRestoreBy wordAddr Posm.addr Posm.lockSlot F ∧
        (F.start.context.recipient ≠ Posm.addr → ∀ n ∈ Frame.Run.spine F.run,
          wordAddr (tload Posm.addr n.start.state.world Posm.lockSlot) =
            wordAddr (tload Posm.addr F.start.state.world Posm.lockSlot)) := by
  intro F scope
  refine transient_restored_scoped (P := ScopeFrame L) (fun c h kept => h.child runs c kept) ?_ F scope
    (protected_of_code scope.posmCodedStart)
  intro F scope recipient _ calls
  have frame := scope.posmFrame recipient
  have kept := lockKept_of_callsRestoreBy scope.posmCodedStart calls
  have restored := (rules F frame (allStaticProtectedKept F) scope.facts.frameSized_core).1.lockRestored kept
  intro e exited finished
  obtain ⟨i, r', stepped, at_⟩ := halt_of_finished F.run finished
  have member := List.mem_of_getElem? at_
  rcases e with ⟨o, s⟩ | ⟨o, s⟩ | ⟨o, s⟩
  · have stepped' : step r' = .ok (.exit (.finished o s)) := by
      rw [stepped, exited]
      rfl
    have transient := (finished_step_state (frame.not_selfdestruct member) stepped').2
    have finish : IsFinishNode (⟨r', F.exit, .halt stepped⟩ : Frame.Run.Node) = true := by
      simp only [IsFinishNode, Frame.Run.Node.head, exited]
    have same := restored _ member finish
    unfold locker nodeWorldN at same
    unfold tload at same ⊢
    change wordAddr ((Std.TreeMap.getD s.world.transientStorage Posm.addr Storage.empty).get _).toNat = _
    rw [transient]
    exact same
  · rw [exited] at finished
    cases finished
  · rw [exited] at finished
    cases finished

/-! ## What the invariant reads of the manager -/

/-- **The invariant holds in a world with the position manager's storage of one where it holds
and the three manager words of the reading's position record**: the manager's other words are not
read. -/
theorem IntegrityInvIn.of_positionWords {hist : History} {run : List Item} {read : World} {t : U256}
    {w w' : World} (inv : IntegrityInvIn hist run read t w)
    (posm : ∀ k, sload Posm.addr w' k = sload Posm.addr w k)
    (words : ∀ j < 3, sload manager w' (hashSlot (positionPre (Lp.position read t)) j) =
      sload manager w (hashSlot (positionPre (Lp.position read t)) j)) :
    IntegrityInvIn hist run read t w' := by
  have info : Posm.info w' t = Posm.info w t := posm _
  have owner : Lp.owner w' t = Lp.owner w t := by unfold Lp.owner; rw [posm]
  have approved : Lp.approved w' t = Lp.approved w t := by unfold Lp.approved; rw [posm]
  have subscriber : Lp.subscriber w' t = Lp.subscriber w t := by unfold Lp.subscriber; rw [posm]
  have operator : ∀ h a, Lp.IsOperator w' h a ↔ Lp.IsOperator w h a := by
    intro h a
    unfold Lp.IsOperator
    rw [posm]
  have filed : ∀ p, Blanc.V4.filedUnder w' p = Blanc.V4.filedUnder w p := by
    intro p
    unfold Blanc.V4.filedUnder
    simp only [posm]
  have position : Lp.position w' t = Lp.position w t := by
    unfold Lp.position Lp.poolKey
    rw [info, filed]
  have has : Lp.hasSubscriber w' t = Lp.hasSubscriber w t := by
    unfold Lp.hasSubscriber
    rw [info]
  obtain ⟨⟨sOwner, sPosition, sLiquidity, sLast, sHas, sSub, sInfo⟩, ⟨record, filedKept⟩, closed⟩ := inv.1
  have atRead : Lp.position w' t = Lp.position read t := position.trans sPosition
  have liquidity : Lp.liquidity w' t = Lp.liquidity w t := by
    unfold Lp.liquidity positionLiquidity
    rw [position, sPosition, words 0 (by decide)]
  have last : ∀ i : Fin 2, positionLast w' (Lp.position w' t) i = positionLast w (Lp.position w t) i := by
    intro i
    unfold positionLast
    rw [position, sPosition]
    exact words _ (by omega)
  have mayAct : ∀ a, Lp.ApprovedOrOwner w' a t ↔ Lp.ApprovedOrOwner w a t := by
    intro a
    unfold Lp.ApprovedOrOwner
    rw [owner, approved, operator]
  have filed' : FiledKept read t w' := fun j lt => (posm _).trans (filedKept j lt)
  refine ⟨⟨⟨owner.trans sOwner, atRead, liquidity.trans sLiquidity,
    fun side => (last side.idx).trans (sLast side), has.trans sHas, subscriber.trans sSub,
      (congrArg (· / 2 ^ 8) info).trans sInfo⟩, ⟨by rw [info]; exact record, filed'⟩,
    fun account apart may => closed account apart ((mayAct account).mp may)⟩, filed'⟩

/-- `IntegrityInvIn.of_positionWords` over `[]`. -/
theorem IntegrityInv.of_positionWords {hist : History} {read : World} {t : U256} {w w' : World}
    (inv : IntegrityInv hist read t w) (posm : ∀ k, sload Posm.addr w' k = sload Posm.addr w k)
    (words : ∀ j < 3, sload manager w' (hashSlot (positionPre (Lp.position read t)) j) =
      sload manager w (hashSlot (positionPre (Lp.position read t)) j)) :
    IntegrityInv hist read t w' :=
  IntegrityInvIn.of_positionWords inv posm words

/-- `FiledKept` reads only the position manager's storage. -/
theorem FiledKept.of_posm {read : World} {t : U256} {w w' : World} (kept : FiledKept read t w)
    (posm : ∀ k, sload Posm.addr w' k = sload Posm.addr w k) : FiledKept read t w' :=
  fun j lt => (posm _).trans (kept j lt)

end Blanc.V4.Proof

/-! ## Account words along a spine (contract-neutral) -/

namespace Blanc.Chain.CallView

open Jaune Blanc.Chain

/-- A plain step of a frame not running as `a` keeps `a`'s words, when `a` holds code. -/
theorem NextAt.sload_other {F : Frame.Run.Node} {i : Nat} (c : NextAt F i) {a : Address}
    (coded : (c.r.state.world.state.get a).code.size ≠ 0) (other : c.r.context.recipient ≠ a)
    (k : Nat) : sload a c.state.world k = sload a c.r.state.world k := by
  unfold sload
  exact congrArg U256.toNat
    (Blanc.Lift.next_sload_eq (.inl coded) c.stepped fun _ recipient => absurd recipient other)

/-- A frame's last instruction keeps a protected account's storage, if the frame does not run as
it or the instruction is no `SELFDESTRUCT`. -/
theorem HaltAt.storage_kept {F : Frame.Run.Node} {i : Nat} (c : HaltAt F i) {a : Address}
    (prot : c.r.state.world.state.Protected a)
    (safe : c.r.context.recipient ≠ a ∨ c.r.getOp ≠ some (.halt .selfdestruct)) :
    ∀ e, c.out = .ok e → Frame.rawFinished c.out = true →
      (e.state.world.state.get a).storage = (c.r.state.world.state.get a).storage := by
  intro e out finished
  have stepped : step c.r = .ok (.exit e) := by
    rw [c.stepped, out]
    rfl
  rcases safe with other | noDestruct
  · exact (step_keeps a c.r (.exit e) other prot stepped).storage
  · rcases e with ⟨o, s⟩ | ⟨o, s⟩ | ⟨o, s⟩
    · exact congrArg (fun st : State => (st.get a).storage) (finished_step_state noDestruct stepped).1
    · rw [out] at finished
      cases finished
    · rw [out] at finished
      cases finished

/-- **A kept call returns its child's exit world to the caller**, for every account holding code at
the call site. -/
theorem RanAt.returned_kept {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) {a : Address}
    (coded : (c.r.state.world.state.get a).code.size ≠ 0) (kept : succeeded c.made.result = true) :
    ∃ e, c.raw = .ok e ∧ AccountKept a e.state.world c.state.world := by
  have commits : Frame.settlementCommits c.f c.raw = true :=
    (succeeded_bind_settle c.f c.raw).symm.trans kept
  obtain ⟨out', gas, sg, w, sub, trail, success⟩ := Frame.settlementCommits_iff.mp commits
  obtain ⟨e, rawEq, settled⟩ := Except.bind_eq_ok success
  have settleKept : AccountKept a e.state.world w :=
    (settle_world settled).2 a (create_recipient_ne c.stepped coded)
  obtain ⟨res, resEq, world⟩ := resumeCaller_ok_world c.returned
  rw [success] at resEq
  cases resEq
  refine ⟨e, rawEq, ?_⟩
  rw [world]
  exact settleKept

end Blanc.Chain.CallView

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## The filed key, over every frame -/

/-- Where the filed words are kept and the key was filed at the reading, the check before a filing
fails. -/
theorem FiledKept.not_unfiled {read : World} {t : U256} {w : World} (kept : FiledKept read t w)
    (filed : KeyFiled read t) : ¬ Unfiled read t w := by
  unfold Unfiled spacingBits
  rw [kept 1 (by decide)]
  exact filed

/-- **What a call observes for the filed key**: the filed words are kept where its caller
resumes. -/
def FiledSeen (read : World) (t : U256) : Item → Prop
  | .call _ _ after => FiledKept read t after
  | .step _ => True

/-- The frames of the filed-key carry: frames of the scope that finish. -/
def FiledFrm (L : List Item) (F : Frame.Run.Node) : Prop :=
  ScopeFrame L F ∧ Frame.rawFinished F.exit = true

/-- **What the filed-key carry assumes** of the items `L` lists: the frame rules, the code fact,
the key filed at the reading, and the hash premise for the frames of the position manager, with
the owner's operator word kept apart. -/
structure FiledHyps (hist : History) (run : List Item) (read : World) (t : U256) (L : List Item) : Prop where
  rules : PosmFrameRules
  runs : PosmCodeRunsIn L
  keyFiled : KeyFiled read t
  ownerApart : PosmSlotsApart hist read t (Lp.owner read t) run
  posmApart : ∀ F, Listed L F → PosmFrame F → ∀ a, PosmSlotsApart hist read t a run →
    PosmPreApart (ownHashes F ++ watchedPre read t a)

/-- **The filed-key carry**: no frame stores to the three words of the key filed under the
reading's id bits, while they are kept. -/
theorem filedCarry {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
    (h : FiledHyps hist run read t L) :
    SpineCarry (FiledFrm L) (fun _ => False) (FiledKept read t) (FiledSeen read t) where
  instruction := fun _ _ _ => trivial
  next := by
    intro F i c frm upTo
    let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
    have at_ : (Frame.Run.spine F.run)[i]? = some node := c.onSpine
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? at_
    have kept : FiledKept read t c.r.state.world := upTo i (Nat.le_refl i) node at_
    have ctx : c.r.context = F.start.context := spine_context F.run node member
    by_cases recipient : F.start.context.recipient = Posm.addr
    · have frame := frm.1.posmFrame recipient
      have stores := ((h.rules F frame (allStaticProtectedKept F) frm.1.facts.frameSized_core).2
        read t (Lp.owner read t) (h.posmApart F frm.1.listed frame _ h.ownerApart))
      intro j lt
      rcases PosmFrame.next_word frame frm.1.posmCodedStart c (k := filedSlot read t j)
          (Nat.mod_lt _ (by decide)) with same | ⟨st, -⟩
      · exact same.trans (kept j lt)
      · exact absurd (stores.filed node j lt st)
          (SpineUpTo.not_checkedBefore upTo at_ fun x kept' => kept'.not_unfiled h.keyFiled)
    · exact kept.of_posm (c.sload_other (frm.1.posmCoded member) (by rw [ctx]; exact recipient))
  halt := by
    intro F i c frm upTo e out finished
    let node : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have kept : FiledKept read t c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
    have ctx : c.r.context = F.start.context := spine_context F.run node member
    have safe : c.r.context.recipient ≠ Posm.addr ∨ c.r.getOp ≠ some (.halt .selfdestruct) := by
      by_cases recipient : F.start.context.recipient = Posm.addr
      · exact .inr ((frm.1.posmFrame recipient).not_selfdestruct member)
      · exact .inl (by rw [ctx]; exact recipient)
    have storage := c.storage_kept (protected_of_code (frm.1.posmCoded member)) safe e out finished
    exact kept.of_posm fun k => by unfold sload; rw [storage]
  callDone := by
    intro F i c frm upTo
    let node : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have kept : FiledKept read t c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
    have keptP := c.kept.2 Posm.addr (.inr (frm.1.posmCoded member))
    have after : FiledKept read t c.state.world := kept.of_posm keptP.sload_eq
    exact ⟨after, after⟩
  enter := by
    intro F i c frm upTo
    have kept : FiledKept read t c.r.state.world := upTo i (Nat.le_refl i) c.node c.onSpine
    exact kept.of_posm (callRan_entry_words (n := c.node) rfl (frm.1.posmCoded c.node_mem)).1
  rollback := by
    intro F i c frm upTo failed
    have kept : FiledKept read t c.r.state.world := upTo i (Nat.le_refl i) c.node c.onSpine
    obtain ⟨-, accounts⟩ := c.rollback_words failed
    exact kept.of_posm fun k => by unfold sload; rw [(accounts Posm.addr).1]
  jumped := fun _ _ jump => jump.elim
  descend := fun c frm _ _ kept _ =>
    ⟨frm.1.child h.runs c kept, Frame.finished_of_settlementCommits
      ((succeeded_bind_settle c.f c.raw).symm.trans kept)⟩
  returned := by
    intro F i c frm upTo kept _ exits
    obtain ⟨e, rawEq, keptA⟩ := c.returned_kept (frm.1.posmCoded c.node_mem) kept
    exact (exits e rawEq).of_posm keptA.sload_eq
  callSeen := fun _ _ _ _ after => after

/-! ## The integrity carry: hypotheses and frames -/

/-- **A call the carry jumps**: a call to the position manager sent by an account that may act on
the position at the reading. `KeptBy` speaks for it. -/
def IntegrityJumped (read : World) (t : U256) (made : Call) : Prop :=
  Lp.RunsPosm made.message.context ∧ Lp.ApprovedOrOwner read (sentBy made) t

/-- **What the integrity carry assumes** of the items `L` lists: the filed-key carry's
hypotheses; the position exists at the reading; the conduct premises over `L` (`KeptBy`,
`NoPermitAccepted`, `NoCallFromZero`, the callers' hash premise); the manager's callback fact; the
hash premise for the manager's frames (C3b); and the filed words kept after every call `L` lists
(the filed-key carry's conclusion). The hash premises range over what was hashed in the history and
in `run` (`[]` for a recorded block; the block so far and what the transaction tried for the
span). -/
structure CarryHyps (hist : History) (run : List Item) (read : World) (t : U256) (L : List Item) : Prop
    extends FiledHyps hist run read t L where
  exists_ : Lp.owner read t ≠ 0
  keptBy : KeptBy hist read t run L
  noPermit : NoPermitAccepted (Lp.owner read t) t L
  noZero : NoCallFromZero L
  callers : CallersSlotsApartIn hist read t run L
  callsBack : ManagerCallsBackToUnlocker L
  managerApart : ∀ F, Listed L F → ManagerFrame F → Frame.rawFinished F.exit = true → FrameSized F →
    PreApart (frameHashes F ++ namedPre F ++ (Lp.position read t).readPre)
  filedAfter : ∀ made inside after, Item.call made inside after ∈ everywhere L → FiledKept read t after

/-- **The frames the integrity carry examines**: frames of the scope that finish, entered by a
call `L` lists that succeeded; of the position manager, sent by an account that may not act at
the reading, not entered with `multicall` when the manager sends them, and, entered with
`unlockCallback` by the manager, under a stranger's lock; of the manager, entered with `unlock` by
the position manager under a stranger's lock, and no `modifyLiquidity` of the position manager
whose salt is `t`. -/
structure CarryFrm (hist : History) (run : List Item) (read : World) (t : U256) (L : List Item)
    (F : Frame.Run.Node) :
    Prop where
  scope : ScopeFrame L F
  finished : Frame.rawFinished F.exit = true
  own : ∃ made inside after, Item.call made inside after ∈ everywhere L ∧
    made.message.context = F.start.context ∧ succeeded made.result = true
  member : F.start.context.recipient = Posm.addr → ¬ Lp.ApprovedOrOwner read (senderOf F) t
  notMulticall : F.start.context.recipient = Posm.addr → senderOf F = manager →
    entrySelector F ≠ selector "multicall(bytes[])"
  callback : F.start.context.recipient = Posm.addr → entrySelector F = selCallbackEntry →
    senderOf F = manager → StrangerIn hist run read t (locker (nodeWorldN F))
  unlockLock : F.start.context.recipient = manager → entrySelector F = selUnlockSent →
    senderOf F = Posm.addr → StrangerIn hist run read t (locker (nodeWorldN F))
  notLiquidity : F.start.context.recipient = manager → senderOf F = Posm.addr →
    entrySelector F = selModifyLiquidity → calldataWord F.start.context.calldata 8 ≠ t.toNat

namespace CarryFrm

variable {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
  {F : Frame.Run.Node}

theorem managerCodedStart (frm : CarryFrm hist run read t L F) :
    (F.start.state.world.state.get manager).code.size ≠ 0 := by
  change (F.start.state.world.state.getCode manager).size ≠ 0
  rw [frm.scope.facts.stored]
  exact managerCode_size_ne

/-- **A frame of the position manager the carry examines meets the per-step rule's
hypotheses.** -/
theorem posmHyps (h : CarryHyps hist run read t L) (frm : CarryFrm hist run read t L F)
    (recipient : F.start.context.recipient = Posm.addr) : PosmStepHyps hist run read t F := by
  obtain ⟨made, inside, after, mem, ctx, ok⟩ := frm.own
  have frame := frm.scope.posmFrame recipient
  have runs : Lp.RunsPosm made.message.context := by
    rw [ctx]
    exact ⟨recipient, frame.code⟩
  have sender : sentBy made = senderOf F := by
    unfold sentBy senderOf
    rw [ctx]
  have notPermits := notPermits_of_not_accepted ctx runs ok (h.noPermit made inside after mem)
  refine ⟨h.rules F, frame, allStaticProtectedKept F, frm.scope.facts.frameSized_core,
    h.posmApart F frm.scope.listed frame, h.exists_, h.keyFiled, ⟨?_, ?_, frm.member recipient⟩,
    notPermits.1, notPermits.2, frm.callback recipient,
    lockKept_of_callsRestoreBy frm.scope.posmCodedStart (scope_lock h.rules h.runs F frm.scope).2.1,
    frm.scope.posmCodedStart, frm.managerCodedStart⟩
  · rw [← sender]
    exact h.noZero made inside after mem runs
  · rw [← sender]
    exact h.callers made inside after mem runs

end CarryFrm

/-! ## The integrity carry: the rules for a frame of the scope -/

namespace ScopeFrame

variable {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
  {F : Frame.Run.Node}

/-- **`callDone`, in any frame of the scope**: a call that finished at entry keeps the two
contracts' storage, and starts where the invariant holds. -/
theorem callDone (scope : ScopeFrame L F) {i : Nat} (c : DoneAt F i)
    (upTo : SpineUpTo (IntegrityInvIn hist run read t) F i) :
    IntegrityInvIn hist run read t c.state.world ∧ IntegritySeenIn hist run read t c.item := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have inv : IntegrityInvIn hist run read t c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
  obtain ⟨-, kept⟩ := c.kept
  have kp := kept Posm.addr (.inr (scope.posmCoded member))
  have km := kept manager (.inr (scope.managerCoded member))
  refine ⟨inv.of_sameBooks (.of_storage kp.storage km.storage), ?_⟩
  have same : SameBooks c.r.state.world c.f.enteredWorld :=
    ⟨callDone_entry_words (a := Posm.addr) (n := node) rfl,
      callDone_entry_words (a := manager) (n := node) rfl⟩
  unfold DoneAt.item
  exact IntegrityInvIn.seen (made := ⟨some c.r.context, c.f.message, false, c.f.enteredWorld, c.result⟩)
    (inv.of_sameBooks same) _ _

/-- **`enter`, in any frame of the scope**: a call's child starts where the invariant holds. -/
theorem enter (scope : ScopeFrame L F) {i : Nat} (c : RanAt F i)
    (upTo : SpineUpTo (IntegrityInvIn hist run read t) F i) :
    IntegrityInvIn hist run read t c.cr.state.world := by
  have inv : IntegrityInvIn hist run read t c.r.state.world := upTo i (Nat.le_refl i) c.node c.onSpine
  exact inv.of_sameBooks
    ⟨(callRan_entry_words (n := c.node) rfl (scope.posmCoded c.node_mem)).1,
      (callRan_entry_words (n := c.node) rfl (scope.managerCoded c.node_mem)).1⟩

/-- **`returned`, in any frame of the scope**: a kept call returns its child's exit world's
storage of the two contracts. -/
theorem returned (scope : ScopeFrame L F) {i : Nat} (c : RanAt F i)
    (kept : succeeded c.made.result = true)
    (exits : ∀ e, c.raw = .ok e → IntegrityInvIn hist run read t e.state.world) :
    IntegrityInvIn hist run read t c.state.world := by
  obtain ⟨e, rawEq, keptP⟩ := c.returned_kept (scope.posmCoded c.node_mem) kept
  obtain ⟨e', rawEq', keptM⟩ := c.returned_kept (scope.managerCoded c.node_mem) kept
  rw [rawEq] at rawEq'
  cases rawEq'
  exact (exits e rawEq).of_sameBooks (.of_storage keptP.storage keptM.storage)

end ScopeFrame

namespace CarryFrm

variable {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
  {F : Frame.Run.Node}

/-- **`next`, in a frame not of the position manager**: the position manager's words are kept;
of the manager's words, a store to the reading's position record would be a `modifyLiquidity` of
the position manager for `t` (C3b, `positionStore_byPosm`), which the frame is not. -/
theorem next_other (h : CarryHyps hist run read t L) (frm : CarryFrm hist run read t L F)
    (recipient : F.start.context.recipient ≠ Posm.addr) {i : Nat} (c : NextAt F i)
    (upTo : SpineUpTo (IntegrityInvIn hist run read t) F i) :
    IntegrityInvIn hist run read t c.state.world := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have at_ : (Frame.Run.spine F.run)[i]? = some node := c.onSpine
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? at_
  have inv : IntegrityInvIn hist run read t c.r.state.world := upTo i (Nat.le_refl i) node at_
  have ctx : c.r.context = F.start.context := spine_context F.run node member
  refine inv.of_positionWords
    (c.sload_other (frm.scope.posmCoded member) (by rw [ctx]; exact recipient)) ?_
  intro j lt
  by_cases mgr : F.start.context.recipient = manager
  · by_cases hs : c.r.context.code.getOp c.r.pc = some (.next (.plain .sstore)) ∧
        c.r.state.stack.headD 0 = (hashSlot (positionPre (Lp.position read t)) j).toU256
    · exfalso
      have isStore : Blanc.Lift.IsSStoreNode node := ⟨hs.1, _, _, rfl⟩
      have key : (Blanc.Lift.SStoreKey node).toNat = hashSlot (positionPre (Lp.position read t)) j := by
        have key' : Blanc.Lift.SStoreKey node = (hashSlot (positionPre (Lp.position read t)) j).toU256 :=
          hs.2
        rw [key']
        exact U256.toNat_toU256_of_lt (Nat.mod_lt _ (by decide))
      have frame : ManagerFrame F := ⟨beq_iff_eq.mpr mgr, frm.scope.facts.executes mgr,
        frm.scope.facts.entered, frm.scope.facts.noStateGas⟩
      have sized := frm.scope.facts.frameSized_core
      obtain ⟨caller, sel, salt⟩ := positionStore_byPosm frame frm.finished sized member isStore lt key
        (h.managerApart F frm.scope.listed frame frm.finished sized)
      apply frm.notLiquidity mgr caller sel
      rw [← Blanc.Lift.UniswapV4.PoolManager.calldataWord_eq]
      exact congrArg U256.toNat salt
    · unfold sload
      exact congrArg U256.toNat (Blanc.Lift.next_sload_eq (.inl (frm.scope.managerCoded member))
        c.stepped fun op _ eq => hs ⟨op, eq⟩)
  · exact c.sload_other (frm.scope.managerCoded member) (by rw [ctx]; exact mgr) _

/-- **`halt`, in a frame not of the position manager**: the last instruction keeps the position
manager's storage (the frame does not run as it) and the manager's (the manager's code has no
`SELFDESTRUCT`). -/
theorem halt_other (frm : CarryFrm hist run read t L F) (recipient : F.start.context.recipient ≠ Posm.addr)
    {i : Nat} (c : HaltAt F i) (upTo : SpineUpTo (IntegrityInvIn hist run read t) F i) :
    ∀ e, c.out = .ok e → Frame.rawFinished c.out = true → IntegrityInvIn hist run read t e.state.world := by
  intro e out finished
  let node : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have inv : IntegrityInvIn hist run read t c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
  have ctx : c.r.context = F.start.context := spine_context F.run node member
  have posmS := c.storage_kept (protected_of_code (frm.scope.posmCoded member))
    (.inl (by rw [ctx]; exact recipient)) e out finished
  have safe : c.r.context.recipient ≠ manager ∨ c.r.getOp ≠ some (.halt .selfdestruct) := by
    by_cases mgr : F.start.context.recipient = manager
    · exact .inr (code_spine_safe (a := manager) (code := managerCode) frm.scope.facts.entered.pc
        frm.scope.facts.executes node member (by rw [ctx]; exact mgr)).1
    · exact .inl (by rw [ctx]; exact mgr)
  have mgrS := c.storage_kept (protected_of_code (frm.scope.managerCoded member)) safe e out finished
  exact inv.of_sameBooks (.of_storage posmS mgrS)

end CarryFrm

namespace CarryFrm

variable {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
  {F : Frame.Run.Node}

theorem manager_ne_posm : manager ≠ Posm.addr := by decide +kernel

/-- The spawn a call that ran code records. -/
theorem _root_.Blanc.Chain.CallView.RanAt.nodeSpawn {G : Frame.Run.Node} {i : Nat} (c : RanAt G i) :
    nodeSpawn c.node = some ⟨c.f, c.raw >>= settle c.f, false, Frame.settlementCommits c.f c.raw⟩ :=
  rfl

/-- **`descend`**: the child of a kept call the carry does not jump is a frame the carry examines.
Who sends the child is the parent's account, or, at a `DELEGATECALL`, the parent's sender into the
parent's account (`step_spawn_callerRoute`). A position-manager frame sent by the manager has a
manager frame for parent (a delegated one would have a parent of the position manager sent by the
manager, entered with `multicall`, which the manager never sends); with `unlockCallback`, that
parent is entered with `unlock` by the position manager (C3a), whose lock its spine keeps. A
manager frame sent by the position manager has a position-manager parent (the manager's code makes
no `DELEGATECALL`): its `unlock` call is made under its stranger sender's lock (`unlockCalls`), and
its `modifyLiquidity` call with salt `t` after a check the invariant refutes (`liquidityCalls`). -/
theorem descend (h : CarryHyps hist run read t L) (frm : CarryFrm hist run read t L F) {i : Nat}
    (c : RanAt F i) (upTo : SpineUpTo (IntegrityInvIn hist run read t) F i)
    (kept : succeeded c.made.result = true) (notJumped : ¬ IntegrityJumped read t c.made) :
    CarryFrm hist run read t L c.childNode := by
  have member := c.node_mem
  have ctxChild : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
  have ctxP : c.r.context = F.start.context := spine_context F.run c.node member
  have scopeC := frm.scope.child h.runs c kept
  have noGas : c.r.context.block.rules.stateGas = none := by
    rw [ctxP]
    exact frm.scope.facts.noStateGas
  obtain ⟨op, hop, route⟩ := step_spawn_callerRoute c.stepped noGas
  rw [ctxP] at route
  have senderC : senderOf c.childNode = c.f.message.context.caller := by
    change c.cr.context.caller = _
    rw [ctxChild]
  have recipientC : c.childNode.start.context.recipient = c.f.message.context.recipient := by
    change c.cr.context.recipient = _
    rw [ctxChild]
  have selC : entrySelector c.childNode = calldataSelector c.f.message.context.calldata := by
    change calldataSelector c.cr.context.calldata = _
    rw [ctxChild]
  have lockEntry : locker (nodeWorldN c.childNode) = locker (nodeWorldN c.node) := by
    unfold locker nodeWorldN
    exact congrArg wordAddr ((callRan_entry_words (n := c.node) rfl (frm.scope.posmCoded member)).2.1 _)
  have delegateMulticall : op = .delegatecall → F.start.context.recipient = Posm.addr →
      entrySelector F = selector "multicall(bytes[])" := by
    intro hd recipient
    subst hd
    exact (Blanc.Lift.UniswapV4.PositionManager.DelegateSite.delegatecall_entrySelector
      (frm.scope.posmFrame recipient).code frm.scope.facts.entered.pc frm.scope.facts.entered.stack
      member hop).2
  have delegateManager : op = .delegatecall → F.start.context.recipient ≠ manager := by
    intro hd mgr
    subst hd
    exact (code_spine_safe (a := manager) (code := managerCode) frm.scope.facts.entered.pc
      frm.scope.facts.executes c.node member (by change c.r.context.recipient = manager; rw [ctxP]; exact mgr)).2.1 hop
  -- A position-manager child sent by the manager has a manager parent.
  have managerParent : c.f.message.context.recipient = Posm.addr →
      c.f.message.context.caller = manager → F.start.context.recipient = manager := by
    intro recipient sender
    rcases route with callerEq | ⟨hd, callerEq, recipEq⟩
    · rw [← callerEq]
      exact sender
    · have posm : F.start.context.recipient = Posm.addr := recipEq.symm.trans recipient
      exact absurd (delegateMulticall hd posm) (frm.notMulticall posm (callerEq.symm.trans sender))
  -- A manager child sent by the position manager has a position-manager parent.
  have posmParent : c.f.message.context.recipient = manager →
      c.f.message.context.caller = Posm.addr → F.start.context.recipient = Posm.addr := by
    intro recipient sender
    rcases route with callerEq | ⟨hd, -, recipEq⟩
    · rw [← callerEq]
      exact sender
    · exact absurd (recipEq.symm.trans recipient) (delegateManager hd)
  refine ⟨scopeC, Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept),
    ⟨c.made, _, _, frm.scope.item_mem c, ctxChild.symm, kept⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro recipient may
    apply notJumped
    refine ⟨?_, ?_⟩
    · change Lp.RunsPosm c.f.message.context
      rw [← ctxChild]
      exact ⟨recipient, scopeC.posmExec recipient⟩
    · change Lp.ApprovedOrOwner read c.f.message.context.caller t
      rw [← senderC]
      exact may
  · intro recipient sender
    rw [recipientC] at recipient
    rw [senderC] at sender
    have mgr := managerParent recipient sender
    rw [selC]
    have ne := Blanc.Lift.UniswapV4.PoolManager.managerFrame_spawn_ne_multicall
      (frm.scope.facts.executes mgr) frm.scope.facts.entered.pc frm.scope.facts.noStateGas
      (entryFacts_spine_memPotential frm.scope.facts) member c.nodeSpawn
    exact ne
  · intro recipient sel sender
    rw [recipientC] at recipient
    rw [senderC] at sender
    rw [selC] at sel
    have mgr := managerParent recipient sender
    obtain ⟨unlockSel, recipEq⟩ := h.callsBack c.made _ _ (frm.scope.item_mem c) c.r.context rfl
      (by rw [ctxP]; exact mgr) (by rw [ctxP]; exact frm.scope.facts.executes mgr) sel
    rw [ctxP] at unlockSel recipEq
    have stranger := frm.unlockLock mgr unlockSel (recipEq.symm.trans recipient)
    have kept := (scope_lock h.rules h.runs F frm.scope).2.2 (by rw [mgr]; exact manager_ne_posm)
      c.node member
    rw [lockEntry]
    unfold locker nodeWorldN at stranger ⊢
    rw [kept]
    exact stranger
  · intro recipient sel sender
    rw [recipientC] at recipient
    rw [senderC] at sender
    rw [selC] at sel
    have posm := posmParent recipient sender
    have hyps := frm.posmHyps h posm
    have shape := (h.rules F hyps.frame hyps.static hyps.sized).1
    rw [lockEntry, shape.unlockCalls c.node _ member c.nodeSpawn recipient sel]
    exact hyps.sender
  · intro recipient sender sel word
    rw [recipientC] at recipient
    rw [senderC] at sender
    rw [selC] at sel
    have posm := posmParent recipient sender
    have hyps := frm.posmHyps h posm
    have shape := (h.rules F hyps.frame hyps.static hyps.sized).1
    rcases shape.liquidityCalls t c.node _ member c.nodeSpawn recipient sel
        (by change calldataWord c.cr.context.calldata 8 = t.toNat at word; rw [ctxChild] at word; exact word)
      with locker | unminted
    · exact SpineUpTo.not_checkedBefore upTo c.onSpine (fun _ inv => hyps.not_lockerPasses inv) locker
    · exact SpineUpTo.not_checkedBefore upTo c.onSpine (fun _ inv => inv.not_unminted h.exists_) unminted

end CarryFrm

/-! ## The integrity carry -/

/-- Position `t` is the same from `a` to `b` and from `b` to `c`, so from `a` to `c`. -/
theorem SamePosition.trans {t : U256} {a b c : World} (ab : SamePosition t a b)
    (bc : SamePosition t b c) : SamePosition t a c := by
  obtain ⟨o1, p1, l1, f1, h1, s1, i1⟩ := ab
  obtain ⟨o2, p2, l2, f2, h2, s2, i2⟩ := bc
  exact ⟨o2.trans o1, p2.trans p1, l2.trans l1, fun side => (f2 side).trans (f1 side), h2.trans h1,
    s2.trans s1, i2.trans i1⟩

/-- **The `jumped` rule**: across a kept call to the position manager by an account that may act
at the reading, `KeptBy` keeps the position (parts 1 and 2) and the filed key is kept by the
filed-key carry; inside it, nobody new may act (part 3). -/
theorem integrityInv_jumped {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
    (h : CarryHyps hist run read t L) {made : Call} {inside : List Item} {after : World}
    (mem : Item.call made inside after ∈ everywhere L) (jump : IntegrityJumped read t made)
    (inv : IntegrityInvIn hist run read t made.start) :
    IntegrityInvIn hist run read t after ∧ ∀ x ∈ everywhere inside, IntegritySeenIn hist run read t x := by
  obtain ⟨same, closedAfter, nested⟩ := h.keptBy made inside after mem jump.1 jump.2
  have filed := h.filedAfter made inside after mem
  obtain ⟨⟨position, ⟨record, -⟩, closed⟩, -⟩ := inv
  refine ⟨⟨⟨SamePosition.trans position same, ⟨same.2.2.2.2.2.2.trans record, filed⟩,
    fun account apart may => closed account apart (closedAfter account apart may)⟩, filed⟩, ?_⟩
  intro x member
  rcases x with before | ⟨nestedCall, nestedInside, nestedAfter⟩
  · trivial
  · exact fun account apart may =>
      closed account apart (nested nestedCall nestedInside nestedAfter member account apart may)

/-- **The integrity carry** (the frame-level lemma): the `SpineCarry` rules for the invariant
`IntegrityInvIn` over `run` (`IntegrityInv` at `run := []`), over the frames `CarryFrm` admits,
jumping the calls of the accounts that may act at the reading. With `SpineCarry.frame`: in a frame
the carry examines, entered where the invariant holds, the invariant holds at every node and at the
frame's finished exit, and wherever a call of what the frame did starts, nobody new may act. -/
theorem integrityCarry {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
    (h : CarryHyps hist run read t L) :
    SpineCarry (CarryFrm hist run read t L) (IntegrityJumped read t) (IntegrityInvIn hist run read t)
      (IntegritySeenIn hist run read t) where
  instruction := fun _ _ _ => trivial
  next := by
    intro F i c frm upTo
    by_cases recipient : F.start.context.recipient = Posm.addr
    · exact (frm.posmHyps h recipient).next c upTo
    · exact frm.next_other h recipient c upTo
  halt := by
    intro F i c frm upTo
    by_cases recipient : F.start.context.recipient = Posm.addr
    · exact (frm.posmHyps h recipient).halt c upTo
    · exact frm.halt_other recipient c upTo
  callDone := fun c frm upTo => frm.scope.callDone c upTo
  enter := fun c frm upTo => frm.scope.enter c upTo
  rollback := fun c _ upTo failed => integrityInvIn_rollback c upTo failed
  jumped := fun frm mem jump _ inv => integrityInv_jumped h (frm.scope.listed _ mem) jump inv
  descend := fun c frm upTo _ kept notJumped => frm.descend h c upTo kept notJumped
  returned := fun c frm _ kept _ exits => frm.scope.returned c kept exits
  callSeen := fun c _ _ entry _ => integritySeenIn_ran c entry

end Blanc.V4.Proof

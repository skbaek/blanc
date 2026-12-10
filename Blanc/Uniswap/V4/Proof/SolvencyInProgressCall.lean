import Blanc.Uniswap.V4.Proof.SolvencyInProgress
import Blanc.Chain.FrameInProgress

/-!
# Solvency where a call of unknown fate starts

`SolvencyInProgress` reaches the world the next transaction's own call starts in. A call made
inside that transaction starts later, in the middle of frames that may yet fail, so nothing can be
read off what the transaction kept. This file carries the invariant along the frames still
running, from the first instruction of the transaction's call to any place reached with no frame
of the manager in progress (`ReachedOutside manager`): a later step of one of those frames, or the
first instruction of a call one of them makes, the manager's own code included.

On the way the frames in progress run other accounts' code, which keeps the manager's words; a
call that has returned and succeeded is a finished frame, which the headlines' induction crosses
(`seededFrame_token`, `seededFrame_ether`, `retainedFrame_locked`); a call that has returned and
failed left the world as it was. So no prefix form of the manager's own segments is needed.

* `reachedOutside_locked`: the manager stays locked along the walk.
* `reachedOutside_everyCallOK`: `EveryCallOK` holds of what stood before the place.
* `reachedOutside_token`, `reachedOutside_ether`: the token and ether invariants at the place,
  from the invariant where the walk starts.
* `v4_token_at_reached_by_rules`, `v4_solvent_at_reached_by_rules`: for a token that obeys the
  rules through the history, the block so far and what stood before the place: the invariant and
  solvency there, with the manager locked and no allowance from it standing.
* `v4_ether_at_reached`, `v4_solvent_at_reached_ether`: the same in ether.
* `v4_solvent_in_next_transaction_by_rules`, `v4_solvent_in_next_transaction_ether`: both, with
  the premises as a statement about a block in progress has them.

Not covered: a place reached with a frame of the manager itself in progress (a hook called by
`initialize`, a token called by `collectProtocolFees` or read by `sync`, all with the manager
locked). There the walk would cross part of a manager segment, which the segment rules read only
whole.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PoolManager

/-! ## 1. Facts along the walk -/

/-- What a node's first step did is in what its frame did from there on. -/
theorem everywhere_headItems (n : Frame.Run.Node) :
    ∀ item ∈ everywhere (headItems n), item ∈ everywhere (did n.run) := by
  rcases n with ⟨r, out, run⟩
  intro item seen
  cases run with
  | halt hs =>
    change item ∈ everywhere (did (Frame.Run.halt hs))
    rw [did]
    exact seen
  | callDoneEnd hs hen hres =>
    change item ∈ everywhere (did (Frame.Run.callDoneEnd hs hen hres))
    rw [did]
    exact seen
  | callRanEnd hs hen child hres =>
    change item ∈ everywhere (did (Frame.Run.callRanEnd hs hen child hres))
    rw [did]
    exact seen
  | next hs tail =>
    change item ∈ everywhere (did (Frame.Run.next hs tail))
    rw [did]
    exact (mem_everywhere_append (xs := headItems ⟨r, out, .next hs tail⟩)
      (ys := did tail)).mpr (Or.inl seen)
  | callDone hs hen hres tail =>
    change item ∈ everywhere (did (Frame.Run.callDone hs hen hres tail))
    rw [did]
    exact (mem_everywhere_append (xs := headItems ⟨r, out, .callDone hs hen hres tail⟩)
      (ys := did tail)).mpr (Or.inl seen)
  | callRan hs hen child hres tail =>
    change item ∈ everywhere (did (Frame.Run.callRan hs hen child hres tail))
    rw [did]
    exact (mem_everywhere_append (xs := headItems ⟨r, out, .callRan hs hen child hres tail⟩)
      (ys := did tail)).mpr (Or.inl seen)

/-- The node a spine node resumes at is on the same spine. -/
theorem resumed_mem_spine {G n resumed : Frame.Run.Node} (inSpine : n ∈ Frame.Run.spine G.run)
    (resumes : n.parentNext = some resumed) : resumed ∈ Frame.Run.spine G.run :=
  mem_spine_trans inSpine (by
    rw [Blanc.Lift.spine_of_parentNext_some resumes]
    exact List.mem_cons_of_mem _ (Blanc.Lift.spine_self_mem resumed))

/-- **The callee a spine node enters starts with the entry facts**, and as `StaticOK` asks when
the frame does; it is entered by the node's step. -/
theorem FrameEntryFacts.enteredNode {G n callee : Frame.Run.Node} (facts : FrameEntryFacts G)
    (inSpine : n ∈ Frame.Run.spine G.run) (enters : enteredNode? n = some callee) :
    FrameEntryFacts callee ∧ (StaticOK G.start → StaticOK callee.start) ∧
      ∃ f p pc, step n.start = .ok (.spawn f p pc) ∧ enter f = .run callee.start := by
  have static : StaticOK G.start → StaticOK n.start := by
    intro frameStatic
    obtain ⟨v, same, visited⟩ := spine_visit_exists inSpine
    have atVisit := visits_static_ok G.start G.exit G.run frameStatic v visited
    rw [same] at atVisit
    exact atVisit
  rcases n with ⟨r, out, run⟩
  cases run with
  | callRan hs hen child hres tail =>
    obtain rfl : (⟨_, _, child⟩ : Frame.Run.Node) = callee := Option.some.inj enters
    exact ⟨facts.childAt inSpine child hs hen,
      fun frameStatic isStatic => static_child_start hs (static frameStatic)
        (by rw [← Frame.enter_run_context hen]; exact isStatic) hen, _, _, _, hs, hen⟩
  | callRanEnd hs hen child hres =>
    obtain rfl : (⟨_, _, child⟩ : Frame.Run.Node) = callee := Option.some.inj enters
    exact ⟨facts.childAt inSpine child hs hen,
      fun frameStatic isStatic => static_child_start hs (static frameStatic)
        (by rw [← Frame.enter_run_context hen]; exact isStatic) hen, _, _, _, hs, hen⟩
  | halt hs => cases enters
  | next hs tail => cases enters
  | callDone hs hen hres tail => cases enters
  | callDoneEnd hs hen hres => cases enters

/-- **`EveryCallOK` holds of what stood before a reached place**, whether or not the frames in
progress finish. -/
theorem reachedOutside_everyCallOK (tok : Address) {F n : Frame.Run.Node} {before : List Item}
    (reached : ReachedOutside manager F before n) :
    ∀ G : Frame.Run.Node, FrameEntryFacts G → StaticOK G.start → F ∈ Frame.Run.spine G.run →
      EveryCallOK tok before := by
  induction reached with
  | here n =>
    intro G _ _ _ made inside after seen
    simp only [everywhere, List.not_mem_nil] at seen
  | @next n resumed m before other resumes rest ih =>
    intro G facts static inSpine made inside after seen
    rcases mem_everywhere_append.mp seen with inHead | inRest
    · exact frame_everyCallOK tok G facts static made inside after
        (everywhere_of_spine G.run inSpine _ (everywhere_headItems n _ inHead))
    · exact ih G facts static (resumed_mem_spine inSpine resumes) made inside after inRest
  | @enter n callee m before other enters rest ih =>
    intro G facts static inSpine made inside after seen
    obtain ⟨calleeFacts, calleeStatic, -⟩ := facts.enteredNode inSpine enters
    rw [everywhere] at seen
    rcases List.mem_cons.mp seen with isStep | inRest
    · cases isStep
    · exact ih callee calleeFacts (calleeStatic static) (Blanc.Lift.spine_self_mem callee)
        made inside after inRest

/-- **The manager stays locked along the walk**: locked where the walk starts, it is locked at
the place reached. A call that returned and succeeded is a finished frame, which leaves the
manager locked if it found it so (`retainedFrame_locked`). -/
theorem reachedOutside_locked {F n : Frame.Run.Node} {before : List Item}
    (reached : ReachedOutside manager F before n) :
    ∀ G : Frame.Run.Node, FrameEntryFacts G → F ∈ Frame.Run.spine G.run →
      Locked (nodeWorldN F) → Locked (nodeWorldN n) := by
  induction reached with
  | here n => exact fun _ _ _ locked => locked
  | @next n resumed m before other resumes rest ih =>
    intro G facts inSpine locked
    have code := facts.spineHasCode_core inSpine
    refine ih G facts (resumed_mem_spine inSpine resumes) ?_
    rcases n with ⟨r, out, run⟩
    cases run with
    | halt hs => cases resumes
    | callDoneEnd hs hen hres => cases resumes
    | callRanEnd hs hen child hres => cases resumes
    | @next _ pc state _ hs tail =>
      obtain rfl : (⟨_, out, tail⟩ : Frame.Run.Node) = resumed := Option.some.inj resumes
      have kept : AccountKept manager r.state.world state.world :=
        head_keeps manager ⟨r, out, .next hs tail⟩ other (protected_of_code code)
      exact (locked_words (.of_kept kept)).mpr locked
    | @callDone _ child pending pc result state _ hs hen hres tail =>
      obtain rfl : (⟨_, out, tail⟩ : Frame.Run.Node) = resumed := Option.some.inj resumes
      have kept : AccountKept manager r.state.world state.world :=
        parentNext_done_keeps (n := ⟨r, out, .callDone hs hen hres tail⟩) rfl rfl
          (protected_of_code code)
      exact (locked_words (.of_kept kept)).mpr locked
    | @callRan _ child pending pc cr raw state _ hs hen childRun hres tail =>
      obtain rfl : (⟨_, out, tail⟩ : Frame.Run.Node) = resumed := Option.some.inj resumes
      have head : (⟨r, out, .callRan hs hen childRun hres tail⟩ : Frame.Run.Node).head =
          .callRan child cr raw pc state := rfl
      have entry := spawn_entry_words (a := manager) hs hen code
      have lockedStart : Locked cr.state.world :=
        (locked_words ⟨entry.1, entry.2.1⟩).mpr locked
      by_cases kept : succeeded (raw >>= settle child) = true
      · have commits : Frame.settlementCommits child raw = true := by
          rw [← succeeded_settle]; exact kept
        have finished := Frame.finished_of_settlementCommits commits
        obtain ⟨bytes, st, rfl⟩ := finished_form finished
        have lockedEnd : Locked st.world :=
          retainedFrame_locked ⟨cr, _, childRun⟩ (facts.childAt inSpine childRun hs hen) finished
            lockedStart (.finished bytes st) rfl
        have returned : AccountKept manager st.world state.world :=
          (return_keeps manager ⟨r, out, .callRan hs hen childRun hres tail⟩ child cr _ pc state
            head).1 _ rfl commits (create_recipient_ne hs code)
        exact (locked_words (.of_kept returned)).mpr lockedEnd
      · have commits : Frame.settlementCommits child raw = false := by
          rw [← succeeded_settle]; exact Bool.eq_false_iff.mpr kept
        obtain ⟨transientKept, accounts⟩ := undo_world_all
          ⟨r, out, .callRan hs hen childRun hres tail⟩ child cr raw pc state head commits
        have words : WordsEq r.state.world state.world :=
          ⟨fun k => by unfold sload; rw [(accounts manager).1],
            fun k => by unfold tload; rw [transientKept]⟩
        exact (locked_words words).mpr locked
  | @enter n callee m before other enters rest ih =>
    intro G facts inSpine locked
    obtain ⟨calleeFacts, -, f, p, pc, hs, hen⟩ := facts.enteredNode inSpine enters
    have entry := spawn_entry_words (a := manager) hs hen (facts.spineHasCode_core inSpine)
    exact ih callee calleeFacts (Blanc.Lift.spine_self_mem callee)
      ((locked_words ⟨entry.1, entry.2.1⟩).mpr locked)

/-! ## 2. The token invariant along the walk -/

/-- `TokenState.of_words` with a margin `C` carried along. -/
theorem TokenState.of_fall {S : List Bytes} {c : Token} {U : Int} {w w' : World} {K L C : Nat}
    (h : TokenState S c U w (K + C)) (words : WordsEq w w')
    (fall : c.balance w manager + L ≤ c.balance w' manager + K) (le : L ≤ K) :
    TokenState S c U w' (L + C) :=
  h.of_words words (by omega) (by omega)

/-- **The token invariant at a place reached with no frame of the manager in progress.**

The walk starts at a node `F` of a frame that entered as `FrameEntryFacts` says; the token is
honest along what stood before the place (`within`, from a world `prior` and an allowance `left`,
and `TokenRecorded`); and the invariant holds at `F` for whatever of the allowance is left on
arriving there from `prior`. Then it holds at the place, for whatever is left on arriving there.
Nothing is asked of how the frames in progress end. -/
theorem reachedOutside_token {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {c : Token}
    {F n : Frame.Run.Node} {before : List Item} (reached : ReachedOutside manager F before n) :
    ∀ G : Frame.Run.Node, FrameEntryFacts G → F ∈ Frame.Run.spine G.run →
      (∀ item ∈ everywhere before, TokenRecorded S₀ c item) →
      ∀ (U : Int) (C : Nat) (prior : World) (left : Nat),
        (∀ L, c.balance prior manager + L ≤ c.balance (nodeWorldN F) manager + left → L ≤ left →
          TokenState (S₀ ++ listed) c U (nodeWorldN F) (L + C)) →
        ∀ (left' : Nat) (last : World),
          within manager c.addr (fun w => c.balance w manager) left prior before =
            some (left', last) →
          ∀ L, c.balance last manager + L ≤ c.balance (nodeWorldN n) manager + left' → L ≤ left' →
            TokenState (S₀ ++ listed) c U (nodeWorldN n) (L + C) := by
  induction reached with
  | here n =>
    intro G _ _ _ U C prior left start left' last followed L fall le
    obtain ⟨rfl, rfl⟩ := within_nil followed
    exact start L fall le
  | @next n resumed m before other resumes rest ih =>
    intro G facts inSpine recorded U C prior left start left' last followed L fall le
    have code := facts.spineHasCode_core inSpine
    have resumedIn := resumed_mem_spine inSpine resumes
    have recordedHead : ∀ item ∈ everywhere (headItems n), TokenRecorded S₀ c item :=
      fun item seen => recorded item (mem_everywhere_append.mpr (Or.inl seen))
    have recordedRest : ∀ item ∈ everywhere before, TokenRecorded S₀ c item :=
      fun item seen => recorded item (mem_everywhere_append.mpr (Or.inr seen))
    rcases n with ⟨r, out, run⟩
    cases run with
    | halt hs => cases resumes
    | callDoneEnd hs hen hres => cases resumes
    | callRanEnd hs hen child hres => cases resumes
    | @next _ pc state _ hs tail =>
      obtain rfl : (⟨_, out, tail⟩ : Frame.Run.Node) = resumed := Option.some.inj resumes
      change within manager c.addr (fun w => c.balance w manager) left prior
        (Item.step r :: before) = some (left', last) at followed
      obtain ⟨L₁, fall₁, followed₁⟩ := within_step followed
      have atNode : TokenState (S₀ ++ listed) c U r.state.world (L₁ + C) :=
        start L₁ (fallTo_some fall₁).1 (fallTo_some fall₁).2
      have kept : AccountKept manager r.state.world state.world :=
        head_keeps manager ⟨r, out, .next hs tail⟩ other (protected_of_code code)
      exact ih G facts resumedIn recordedRest U C r.state.world L₁
        (fun L' fall' le' => atNode.of_fall (.of_kept kept) fall' le') left' last followed₁ L
        fall le
    | @callDone _ child pending pc result state _ hs hen hres tail =>
      obtain rfl : (⟨_, out, tail⟩ : Frame.Run.Node) = resumed := Option.some.inj resumes
      change within manager c.addr (fun w => c.balance w manager) left prior
        (Item.step r :: Item.call ⟨some r.context, child.message, false, child.enteredWorld,
          result⟩ [] state.world :: before) = some (left', last) at followed
      obtain ⟨L₁, fall₁, followed₁⟩ := within_step followed
      obtain ⟨L₂, fall₂, split⟩ := within_call followed₁
      have notTransfer : transferBy? manager c.addr
          ⟨some r.context, child.message, false, child.enteredWorld, result⟩ = none :=
        transferBy?_none_of (Or.inr rfl)
      rcases split with ⟨a, _, _, _, isTransfer, -⟩ | ⟨-, L₃, inner, L₄, inside, fall₄, followed₄⟩
      · rw [notTransfer] at isTransfer; cases isTransfer
      obtain ⟨rfl, rfl⟩ := within_nil inside
      have atNode : TokenState (S₀ ++ listed) c U r.state.world (L₁ + C) :=
        start L₁ (fallTo_some fall₁).1 (fallTo_some fall₁).2
      have fallIn : c.balance r.state.world manager + L₃ ≤
          c.balance child.enteredWorld manager + L₁ := (fallTo_some fall₂).1
      have leIn : L₃ ≤ L₁ := (fallTo_some fall₂).2
      have fallOut : c.balance child.enteredWorld manager + L₄ ≤
          c.balance state.world manager + L₃ := (fallTo_some fall₄).1
      have leOut : L₄ ≤ L₃ := (fallTo_some fall₄).2
      have kept : AccountKept manager r.state.world state.world :=
        parentNext_done_keeps (n := ⟨r, out, .callDone hs hen hres tail⟩) rfl rfl
          (protected_of_code code)
      exact ih G facts resumedIn recordedRest U C state.world L₄
        (fun L' _ le' => (atNode.of_fall (.of_kept kept)
          (show c.balance r.state.world manager + L' ≤ c.balance state.world manager + L₁ by omega)
          (by omega) : TokenState (S₀ ++ listed) c U state.world (L' + C)))
        left' last followed₄ L fall le
    | @callRan _ child pending pc cr raw state _ hs hen childRun hres tail =>
      obtain rfl : (⟨_, out, tail⟩ : Frame.Run.Node) = resumed := Option.some.inj resumes
      change within manager c.addr (fun w => c.balance w manager) left prior
        (Item.step r :: Item.call ⟨some r.context, child.message, true, cr.state.world,
            raw >>= settle child⟩ (if succeeded (raw >>= settle child) then did childRun else [])
          state.world :: before) = some (left', last) at followed
      obtain ⟨L₁, fall₁, followed₁⟩ := within_step followed
      obtain ⟨L₂, fall₂, split⟩ := within_call followed₁
      have notTransfer : transferBy? manager c.addr
          ⟨some r.context, child.message, true, cr.state.world, raw >>= settle child⟩ = none :=
        transferBy?_none_of (Or.inl fun ctx made => by cases made; exact beq_false_of_ne other)
      rcases split with ⟨a, _, _, _, isTransfer, -⟩ | ⟨-, L₃, inner, L₄, inside, fall₄, followed₄⟩
      · rw [notTransfer] at isTransfer; cases isTransfer
      have atNode : TokenState (S₀ ++ listed) c U r.state.world (L₁ + C) :=
        start L₁ (fallTo_some fall₁).1 (fallTo_some fall₁).2
      have fallIn : c.balance r.state.world manager + L₂ ≤
          c.balance cr.state.world manager + L₁ := (fallTo_some fall₂).1
      have leIn : L₂ ≤ L₁ := (fallTo_some fall₂).2
      have leOut : L₄ ≤ L₃ := (fallTo_some fall₄).2
      have entry := spawn_entry_words (a := manager) hs hen code
      have atStart : TokenState (S₀ ++ listed) c U cr.state.world (L₂ + C) :=
        atNode.of_fall ⟨entry.1, entry.2.1⟩ fallIn leIn
      have head : (⟨r, out, .callRan hs hen childRun hres tail⟩ : Frame.Run.Node).head =
          .callRan child cr raw pc state := rfl
      by_cases kept : succeeded (raw >>= settle child) = true
      · rw [ite_eq_left kept] at inside
        have fallOut : c.balance inner manager + L₄ ≤ c.balance state.world manager + L₃ :=
          (fallTo_some fall₄).1
        have commits : Frame.settlementCommits child raw = true := by
          rw [← succeeded_settle]; exact kept
        have finished := Frame.finished_of_settlementCommits commits
        have childRecorded : ∀ item ∈ everywhere (did childRun), TokenRecorded S₀ c item := by
          intro item seen
          refine recordedHead item ?_
          change item ∈ everywhere [Item.step r, Item.call ⟨some r.context, child.message, true,
            cr.state.world, raw >>= settle child⟩
            (if succeeded (raw >>= settle child) then did childRun else []) state.world]
          rw [ite_eq_left kept, everywhere, everywhere]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ seen))
        obtain ⟨bytes, st, rfl⟩ := finished_form finished
        obtain ⟨atEnd, exits, -⟩ := seededFrame_token apart ⟨cr, _, childRun⟩
          (facts.childAt inSpine childRun hs hen) finished childRecorded U L₂ C L₃ inner inside
          atStart
        obtain ⟨endWords, -⟩ := exits bytes st rfl
        have returned : AccountKept manager st.world state.world :=
          (return_keeps manager ⟨r, out, .callRan hs hen childRun hres tail⟩ child cr _ pc state
            head).1 _ rfl commits (create_recipient_ne hs code)
        exact ih G facts resumedIn recordedRest U C state.world L₄
          (fun L' _ le' => (atEnd.of_fall (endWords.trans (.of_kept returned))
            (show c.balance inner manager + L' ≤ c.balance state.world manager + L₃ by omega)
            (by omega) : TokenState (S₀ ++ listed) c U state.world (L' + C)))
          left' last followed₄ L fall le
      · rw [ite_eq_right kept] at inside
        obtain ⟨rfl, rfl⟩ := within_nil inside
        have commits : Frame.settlementCommits child raw = false := by
          rw [← succeeded_settle]; exact Bool.eq_false_iff.mpr kept
        obtain ⟨transientKept, accounts⟩ := undo_world_all
          ⟨r, out, .callRan hs hen childRun hres tail⟩ child cr raw pc state head commits
        have words : WordsEq r.state.world state.world :=
          ⟨fun k => by unfold sload; rw [(accounts manager).1],
            fun k => by unfold tload; rw [transientKept]⟩
        have sameBalance : c.balance state.world manager = c.balance r.state.world manager :=
          congrFun (c.balance_local state.world r.state.world
            (fun a _ k => by rw [(accounts a).1])) manager
        exact ih G facts resumedIn recordedRest U C state.world L₄
          (fun L' _ le' => (atNode.of_fall words
            (show c.balance r.state.world manager + L' ≤ c.balance state.world manager + L₁ by
              omega)
            (by omega) : TokenState (S₀ ++ listed) c U state.world (L' + C)))
          left' last followed₄ L fall le
  | @enter n callee m before other enters rest ih =>
    intro G facts inSpine recorded U C prior left start left' last followed L fall le
    obtain ⟨L₁, fall₁, followed₁⟩ := within_step followed
    have atNode : TokenState (S₀ ++ listed) c U (nodeWorldN n) (L₁ + C) :=
      start L₁ (fallTo_some fall₁).1 (fallTo_some fall₁).2
    obtain ⟨calleeFacts, -, f, p, pc, hs, hen⟩ := facts.enteredNode inSpine enters
    have entry := spawn_entry_words (a := manager) hs hen (facts.spineHasCode_core inSpine)
    exact ih callee calleeFacts (Blanc.Lift.spine_self_mem callee)
      (fun item seen => recorded item (by rw [everywhere]; exact List.mem_cons_of_mem _ seen))
      U C n.start.state.world L₁
      (fun L' fall' le' => atNode.of_fall ⟨entry.1, entry.2.1⟩ fall' le') left' last followed₁ L
      fall le

/-! ## 3. The ether invariant along the walk -/

/-- **The ether invariant at a place reached with no frame of the manager in progress.**

The walk starts at a node `F` of a frame that entered as `FrameEntryFacts` says, where the ether
in existence is at most `B`, below `2^256`, and the invariant holds; the seeds hold what the
manager hashed in what stood before the place. Then the invariant holds at the place, and the
ether in existence is still at most `B` there. Nothing is asked of how the frames in progress
end. -/
theorem reachedOutside_ether {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {B : Nat} (fitsWord : B < 2 ^ 256)
    {F n : Frame.Run.Node} {before : List Item} (reached : ReachedOutside manager F before n) :
    ∀ G : Frame.Run.Node, FrameEntryFacts G → F ∈ Frame.Run.spine G.run →
      HashedAmong S₀ before → FLe B F.start.state →
      ∀ U : Int, EtherState (S₀ ++ listed) U (nodeWorldN F) 0 →
        EtherState (S₀ ++ listed) U (nodeWorldN n) 0 ∧ FLe B n.start.state := by
  induction reached with
  | here n => exact fun _ _ _ _ fle _ covered => ⟨covered, fle⟩
  | @next n resumed m before other resumes rest ih =>
    intro G facts inSpine hashed fle U covered
    have code := facts.spineHasCode_core inSpine
    have noGas : n.start.context.block.rules.stateGas = none := by
      rw [spine_context G.run n inSpine]
      exact facts.noStateGas
    have resumedIn := resumed_mem_spine inSpine resumes
    have hashedHead : ∀ item ∈ everywhere (headItems n), ∀ pre,
        managerHash? item = some pre → pre ∈ S₀ :=
      fun item seen => hashed item (mem_everywhere_append.mpr (Or.inl seen))
    have hashedRest : HashedAmong S₀ before :=
      fun item seen => hashed item (mem_everywhere_append.mpr (Or.inr seen))
    rcases n with ⟨r, out, run⟩
    cases run with
    | halt hs => cases resumes
    | callDoneEnd hs hen hres => cases resumes
    | callRanEnd hs hen child hres => cases resumes
    | @next _ pc state _ hs tail =>
      obtain rfl : (⟨_, out, tail⟩ : Frame.Run.Node) = resumed := Option.some.inj resumes
      have fleNext : FLe B state := step_fle fle fitsWord hs
      have kept : AccountKept manager r.state.world state.world :=
        head_keeps manager ⟨r, out, .next hs tail⟩ other (protected_of_code code)
      have sameBalance : etherBalance state.world = etherBalance r.state.world :=
        next_node_balance (n := ⟨r, out, .next hs tail⟩) rfl manager
      exact ih G facts resumedIn hashedRest fleNext U (covered.of_words (.of_kept kept) (by
        show etherBalance r.state.world + 0 ≤ etherBalance state.world + 0
        omega))
    | @callDone _ child pending pc result state _ hs hen hres tail =>
      obtain rfl : (⟨_, out, tail⟩ : Frame.Run.Node) = resumed := Option.some.inj resumes
      have fleCheckpoint : FLe B child.checkpoint := step_fle fle fitsWord hs
      have fleNext : FLe B state :=
        (resumeCaller_fle fleCheckpoint (done_fle fitsWord fleCheckpoint hen)).1 state hres
      have kept : AccountKept manager r.state.world state.world :=
        parentNext_done_keeps (n := ⟨r, out, .callDone hs hen hres tail⟩) rfl rfl
          (protected_of_code code)
      have rises : etherBalance r.state.world ≤ etherBalance state.world :=
        callDone_balance_mono (n := ⟨r, out, .callDone hs hen hres tail⟩) rfl noGas
          (lt_of_le_of_lt fle fitsWord) other
      exact ih G facts resumedIn hashedRest fleNext U (covered.of_words (.of_kept kept) (by
        show etherBalance r.state.world + 0 ≤ etherBalance state.world + 0
        omega))
    | @callRan _ child pending pc cr raw state _ hs hen childRun hres tail =>
      obtain rfl : (⟨_, out, tail⟩ : Frame.Run.Node) = resumed := Option.some.inj resumes
      have head : (⟨r, out, .callRan hs hen childRun hres tail⟩ : Frame.Run.Node).head =
          .callRan child cr raw pc state := rfl
      have fleCheckpoint : FLe B child.checkpoint := step_fle fle fitsWord hs
      have fleChild : FLe B cr.state := run_start_fle fitsWord fleCheckpoint hen
      have fleNext : FLe B state :=
        (resumeCaller_fle fleCheckpoint (settled_fle (run_fle fitsWord childRun fleChild))).1
          state hres
      have entry := spawn_entry_words (a := manager) hs hen code
      have ledger := spawn_entry_balance_ledger (a := manager) hs hen noGas
        (lt_of_le_of_lt fle fitsWord) (fun runsAs => absurd runsAs other)
      rw [ite_eq_right other, Nat.add_zero] at ledger
      have atStart : EtherState (S₀ ++ listed) U cr.state.world
          (if cr.context.recipient = manager then cr.context.value.toNat else 0) :=
        covered.of_words ⟨entry.1, entry.2.1⟩ (by
          show bal r.state.world.state manager +
            (if cr.context.recipient = manager then cr.context.value.toNat else 0) ≤
            bal cr.state.world.state manager + 0
          omega)
      by_cases kept : succeeded (raw >>= settle child) = true
      · have commits : Frame.settlementCommits child raw = true := by
          rw [← succeeded_settle]; exact kept
        have finished := Frame.finished_of_settlementCommits commits
        have childHashed : HashedAmong S₀ (did childRun) := by
          intro item seen
          refine hashedHead item ?_
          change item ∈ everywhere [Item.step r, Item.call ⟨some r.context, child.message, true,
            cr.state.world, raw >>= settle child⟩
            (if succeeded (raw >>= settle child) then did childRun else []) state.world]
          rw [ite_eq_left kept, everywhere, everywhere]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ seen))
        obtain ⟨bytes, st, rfl⟩ := finished_form finished
        obtain ⟨exits, -⟩ := seededFrame_ether apart fitsWord ⟨cr, _, childRun⟩
          (facts.childAt inSpine childRun hs hen) finished childHashed fleChild U atStart
        obtain ⟨atEnd, -⟩ := exits bytes st rfl
        have returned : AccountKept manager st.world state.world :=
          (return_keeps manager ⟨r, out, .callRan hs hen childRun hres tail⟩ child cr _ pc state
            head).1 _ rfl commits (create_recipient_ne hs code)
        have sameBalance : etherBalance state.world = etherBalance st.world :=
          callRan_return_balance (n := ⟨r, out, .callRan hs hen childRun hres tail⟩) head commits
            manager
        exact ih G facts resumedIn hashedRest fleNext U (atEnd.of_words (.of_kept returned) (by
          show etherBalance st.world + 0 ≤ etherBalance state.world + 0
          omega))
      · have commits : Frame.settlementCommits child raw = false := by
          rw [← succeeded_settle]; exact Bool.eq_false_iff.mpr kept
        obtain ⟨transientKept, accounts⟩ := undo_world_all
          ⟨r, out, .callRan hs hen childRun hres tail⟩ child cr raw pc state head commits
        have words : WordsEq r.state.world state.world :=
          ⟨fun k => by unfold sload; rw [(accounts manager).1],
            fun k => by unfold tload; rw [transientKept]⟩
        have sameBalance : etherBalance state.world = etherBalance r.state.world :=
          congrArg U256.toNat (accounts manager).2
        exact ih G facts resumedIn hashedRest fleNext U (covered.of_words words (by
          show etherBalance r.state.world + 0 ≤ etherBalance state.world + 0
          omega))
  | @enter n callee m before other enters rest ih =>
    intro G facts inSpine hashed fle U covered
    have code := facts.spineHasCode_core inSpine
    have noGas : n.start.context.block.rules.stateGas = none := by
      rw [spine_context G.run n inSpine]
      exact facts.noStateGas
    obtain ⟨calleeFacts, -, f, p, pc, hs, hen⟩ := facts.enteredNode inSpine enters
    have entry := spawn_entry_words (a := manager) hs hen code
    have ledger := spawn_entry_balance_ledger (a := manager) hs hen noGas
      (lt_of_le_of_lt fle fitsWord) (fun runsAs => absurd runsAs other)
    rw [ite_eq_right other, Nat.add_zero] at ledger
    have fleCheckpoint : FLe B f.checkpoint := step_fle fle fitsWord hs
    have fleCallee : FLe B callee.start.state := run_start_fle fitsWord fleCheckpoint hen
    exact ih callee calleeFacts (Blanc.Lift.spine_self_mem callee)
      (fun item seen => hashed item (by rw [everywhere]; exact List.mem_cons_of_mem _ seen))
      fleCallee U (covered.of_words ⟨entry.1, entry.2.1⟩ (by
        show bal n.start.state.world.state manager + 0 ≤
          bal callee.start.state.world.state manager + 0
        omega))

/-! ## 4. From a block in progress to a place reached in its next transaction -/

/-- **Solvent wherever the manager is locked**, with nothing left unposted: under lock every
tracked delta is zero, so the balance covers the obligations. -/
theorem CoveredAt.solvent_of_locked {S : List Bytes} {c : Address} {U : Int} {K : Nat}
    {w : World} {balance : Nat} (h : CoveredAt S c U K w balance) (unposted : 0 ≤ U)
    (locked : Locked w) {holders : Finset Address} {positions : Finset Pos}
    (listed : ∀ x ∈ listedPre c holders positions, x ∈ S) :
    obligations w c holders positions ≤ balance := by
  obtain ⟨lockFacts, G, related, le⟩ := h
  have owed := obligations_le_book_on listed related (lockFacts.lockedZero locked)
  have unpostedQ : (0 : ℚ) ≤ (U : ℚ) := by exact_mod_cast unposted
  have marginQ : (0 : ℚ) ≤ (K : ℚ) := Nat.cast_nonneg _
  have coveredQ : (obligations w c holders positions : ℚ) ≤ (balance : ℚ) := by linarith
  exact_mod_cast coveredQ

/-- **Where a transaction's own call starts, the manager's code is in place and the call is not
static**: from a state that holds the manager's code, in a block without state gas. -/
theorem transactionStart_rootCode {ctx : BlockContext} (noGas : ctx.rules.stateGas = none)
    {state : State} {admitted : Transaction.Admitted} {tx : Jaune.Transaction}
    {prepared : Transaction.Prepared} (coded : state.getCode manager = managerCode)
    (prepares : Transaction.prepare ctx state admitted tx = .ok prepared)
    {f : Frame} {refund : Nat}
    (framed : TopLevel.prepare prepared.input = .ok (.frame f.message f.checkpoint refund))
    {execution : TopLevel.Execution} (entered : f.topLevelExecution? = some execution) :
    RootCodeAt execution manager managerCode ∧ execution.running.context.isStatic = false := by
  obtain ⟨inputOK, inputBlock, codeAtInput⟩ :=
    transaction_prepare_code managerCode_size_ne coded prepares
  have inputNoGas : prepared.input.message.context.block.rules.stateGas = none := by
    rw [inputBlock]
    exact noGas
  obtain ⟨atCheckpoint, executes, depositOther, sameBlock⟩ :=
    prepare_code_noStateGas managerCode_size_ne Owed.managerCode_not_designator inputNoGas inputOK
      codeAtInput framed
  obtain ⟨running, entry, rfl⟩ := Frame.topLevelExecution?_eq_some entered
  obtain ⟨atZero, sameContext, _⟩ := Frame.enterWith_run entry
  refine ⟨⟨atCheckpoint, enterWith_keeps_code managerCode_size_ne atCheckpoint depositOther entry,
    fun runsAs => ?_, depositOther, atZero, ?_⟩, ?_⟩
  · change running.context.recipient = manager at runsAs
    change running.context.code = managerCode
    rw [sameContext] at runsAs ⊢
    exact executes runsAs
  · change running.context.block.rules.stateGas = none
    rw [sameContext, sameBlock]
    exact inputNoGas
  · change running.context.isStatic = false
    rw [sameContext, prepare_static framed]
    exact transaction_prepare_dynamic prepares

/-- **The token invariant at a place reached in the next transaction, by the rules.** Under the
premises of `v4_token_at_next_call_by_rules` up to the transaction's own call, which enters as
`RootEntry` says: a place is reached from the call's first instruction with no frame of the
manager in progress, the seeds hold what the manager hashed in what stood before it, and the
rules hold from the state the transaction lands in, along what stood before the place, to the
world there. Then the token invariant holds in that world with nothing unposted, the manager is
locked there, and no allowance from the manager stands there: whatever the frames in progress and
the transaction then do. -/
theorem v4_token_at_reached_by_rules {hist : History} (forks : UnderManagerForks hist)
    {B : RuleBook} {freshAt : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (obeys : ObeysRules B hist freshAt (hist.runs.length - 1))
    {S₀ listed : List Bytes} (seeds : ∀ x ∈ managerHashed hist, x ∈ S₀)
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {ctx : BlockContext} (noGas : ctx.rules.stateGas = none)
    {ops : List BodyOperation} {start : Body.InterimResult}
    (atEnd : start.state = hist.now.state)
    {ran : Body.RecordedResult} (executed : Body.runRecorded ctx start ops = .ok ran)
    (rootsOK : ∀ root ∈ ran.executions, RootEntry root)
    (hashed : HashedAmong S₀ (ran.executions.map executionDid))
    (rules : RulesOver B (stateWorld hist.now.state) (ran.executions.map executionDid)
      (stateWorld ran.final.state))
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    (prepares : Transaction.prepare ctx ran.final.state admitted tx = .ok prepared)
    {f : Frame} {refund : Nat}
    (framed : TopLevel.prepare prepared.input = .ok (.frame f.message f.checkpoint refund))
    {execution : TopLevel.Execution} (entered : f.topLevelExecution? = some execution)
    (rootOK : RootEntry execution) {before : List Item} {n : Frame.Run.Node}
    (reached : ReachedOutside manager ⟨execution.running, execution.outcome, execution.run⟩
      before n)
    (hashedBefore : HashedAmong S₀ before)
    (rulesToPlace : RulesOver B (stateWorld ran.final.state) before (nodeWorldN n)) :
    TokenState (S₀ ++ listed) B.token 0 (nodeWorldN n) 0 ∧ Locked (nodeWorldN n) ∧
      ∀ spender, B.allowance (nodeWorldN n) manager spender = 0 := by
  obtain ⟨covered, -, zeroLanding⟩ := v4_token_block_in_progress_by_rules forks fresh obeys seeds
    apart noGas atEnd executed rootsOK hashed rules (listed := listed)
  obtain ⟨rootCode, dynamic⟩ := transactionStart_rootCode noGas covered.1 prepares framed entered
  have rootFacts := rootOK.facts rootCode
  have rootStatic : StaticOK execution.running := fun isStatic => by
    rw [dynamic] at isStatic
    cases isStatic
  have callsOK := reachedOutside_everyCallOK B.token.addr reached _ rootFacts rootStatic
    (Blanc.Lift.spine_self_mem _)
  obtain ⟨⟨last, followed, endLe⟩, zeroEnd, answered⟩ :=
    rulesGiveHonesty_over rulesToPlace callsOK zeroLanding
  have recorded : ∀ item ∈ everywhere before, TokenRecorded S₀ B.token item :=
    fun item seen => ⟨hashedBefore item seen, fun call inside after eq => by
      subst eq
      exact answered call inside after seen⟩
  have noFall : B.token.balance (stateWorld ran.final.state) manager ≤
      B.token.balance execution.running.state.world manager := by
    rcases reached.before_eq with ⟨empty, same⟩ | ⟨rest, firstStep⟩
    · rw [empty] at followed
      obtain ⟨-, rfl⟩ := within_nil followed
      rw [same] at endLe
      exact endLe
    · rw [firstStep] at followed
      obtain ⟨L, fall, -⟩ := within_step followed
      have fell : B.token.balance (stateWorld ran.final.state) manager + L ≤
          B.token.balance execution.running.state.world manager + 0 := (fallTo_some fall).1
      omega
  obtain ⟨rootState, transient⟩ :=
    transactionStart_token noGas prepares framed entered covered noFall
  have state := reachedOutside_token apart reached _ rootFacts (Blanc.Lift.spine_self_mem _)
    recorded 0 0 (stateWorld ran.final.state) 0
    (fun L _ le => by
      obtain rfl : L = 0 := Nat.le_zero.mp le
      exact rootState)
    0 last followed 0 endLe (Nat.le_refl 0)
  exact ⟨state, reachedOutside_locked reached _ rootFacts (Blanc.Lift.spine_self_mem _)
    (transient unlockedSlot), zeroEnd⟩

/-- **Solvency for a token at a place reached in the next transaction, by the rules**: under the
premises of `v4_token_at_reached_by_rules`, the manager is solvent in the token in the world at
the place, for the listed holders and positions. For the first instruction of a call, that is the
world the call starts in, whether or not the call, the frames around it or the transaction then
succeed. -/
theorem v4_solvent_at_reached_by_rules {hist : History} (forks : UnderManagerForks hist)
    {B : RuleBook} {freshAt : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (obeys : ObeysRules B hist freshAt (hist.runs.length - 1))
    {S₀ listed : List Bytes} (seeds : ∀ x ∈ managerHashed hist, x ∈ S₀)
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {ctx : BlockContext} (noGas : ctx.rules.stateGas = none)
    {ops : List BodyOperation} {start : Body.InterimResult}
    (atEnd : start.state = hist.now.state)
    {ran : Body.RecordedResult} (executed : Body.runRecorded ctx start ops = .ok ran)
    (rootsOK : ∀ root ∈ ran.executions, RootEntry root)
    (hashed : HashedAmong S₀ (ran.executions.map executionDid))
    (rules : RulesOver B (stateWorld hist.now.state) (ran.executions.map executionDid)
      (stateWorld ran.final.state))
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    (prepares : Transaction.prepare ctx ran.final.state admitted tx = .ok prepared)
    {f : Frame} {refund : Nat}
    (framed : TopLevel.prepare prepared.input = .ok (.frame f.message f.checkpoint refund))
    {execution : TopLevel.Execution} (entered : f.topLevelExecution? = some execution)
    (rootOK : RootEntry execution) {before : List Item} {n : Frame.Run.Node}
    (reached : ReachedOutside manager ⟨execution.running, execution.outcome, execution.run⟩
      before n)
    (hashedBefore : HashedAmong S₀ before)
    (rulesToPlace : RulesOver B (stateWorld ran.final.state) before (nodeWorldN n))
    {holders : Finset Address} {positions : Finset Pos}
    (listedIn : ∀ x ∈ listedPre B.token.addr holders positions, x ∈ S₀ ++ listed) :
    Solvent B.token (nodeWorldN n) holders positions := by
  obtain ⟨state, locked, -⟩ := v4_token_at_reached_by_rules forks fresh obeys seeds apart noGas
    atEnd executed rootsOK hashed rules prepares framed entered rootOK reached hashedBefore
    rulesToPlace
  exact state.coveredAt.solvent_of_locked (Int.le_refl 0) locked listedIn

/-- **The ether invariant at a place reached in the next transaction.** Under the premises of
`v4_solvent_at_next_call_ether` up to the transaction's own call, which enters as `RootEntry`
says: a place is reached from the call's first instruction with no frame of the manager in
progress, and the seeds hold what the manager hashed in what stood before it. Then the ether
invariant holds in the world there with nothing unposted, and the manager is locked there:
whatever the frames in progress and the transaction then do. -/
theorem v4_ether_at_reached {hist : History} (forks : UnderManagerForks hist)
    {freshAt : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (fits : EtherFitsFrom hist (freshAt + 1))
    {S₀ listed : List Bytes} (seeds : ∀ x ∈ managerHashed hist, x ∈ S₀)
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {ctx : BlockContext} (noGas : ctx.rules.stateGas = none)
    {ops : List BodyOperation} {start : Body.InterimResult}
    (atEnd : start.state = hist.now.state)
    (noRewards : ∀ op ∈ ops, NotReward op)
    (budget : totalEther hist.now.state + (ops.map opW).sum < 2 ^ 256)
    {ran : Body.RecordedResult} (executed : Body.runRecorded ctx start ops = .ok ran)
    (rootsOK : ∀ root ∈ ran.executions, RootEntry root)
    (hashed : HashedAmong S₀ (ran.executions.map executionDid))
    {output : BlockOutput} {tx : Jaune.Transaction} {index : Nat}
    {admitted : Transaction.Admitted}
    (admits : Transaction.admit ctx ran.final.state output tx index = .ok admitted)
    {prepared : Transaction.Prepared}
    (prepares : Transaction.prepare ctx ran.final.state admitted tx = .ok prepared)
    (fitsWord : totalEther prepared.input.checkpoint.world.state < 2 ^ 256)
    {f : Frame} {refund : Nat}
    (framed : TopLevel.prepare prepared.input = .ok (.frame f.message f.checkpoint refund))
    {execution : TopLevel.Execution} (entered : f.topLevelExecution? = some execution)
    (rootOK : RootEntry execution) {before : List Item} {n : Frame.Run.Node}
    (reached : ReachedOutside manager ⟨execution.running, execution.outcome, execution.run⟩
      before n)
    (hashedBefore : HashedAmong S₀ before) :
    EtherState (S₀ ++ listed) 0 (nodeWorldN n) 0 ∧ Locked (nodeWorldN n) := by
  obtain ⟨covered, -⟩ := v4_ether_block_in_progress forks fresh fits seeds apart noGas atEnd
    noRewards budget executed rootsOK hashed (listed := listed)
  obtain ⟨rootState, transient⟩ :=
    transactionStart_ether noGas admits prepares fitsWord framed entered covered
  obtain ⟨rootCode, -⟩ := transactionStart_rootCode noGas covered.1 prepares framed entered
  have rootFacts := rootOK.facts rootCode
  have rootTotal : FLe (totalEther prepared.input.checkpoint.world.state)
      execution.running.state := by
    obtain ⟨_, inputBlock, _⟩ := transaction_prepare_code managerCode_size_ne covered.1 prepares
    have atCheckpoint : FLe (totalEther prepared.input.checkpoint.world.state) f.checkpoint :=
      prepare_fle (by rw [inputBlock]; exact noGas) (Nat.le_refl _) framed
    obtain ⟨running, entry, rfl⟩ := Frame.topLevelExecution?_eq_some entered
    have atEntry := enterWith_fle atCheckpoint fitsWord f.checkpoint
    rw [entry] at atEntry
    exact atEntry
  exact ⟨(reachedOutside_ether apart fitsWord reached _ rootFacts (Blanc.Lift.spine_self_mem _)
      hashedBefore rootTotal 0 rootState).1,
    reachedOutside_locked reached _ rootFacts (Blanc.Lift.spine_self_mem _)
      (transient unlockedSlot)⟩

/-- **Solvency in ether at a place reached in the next transaction**: under the premises of
`v4_ether_at_reached`, the manager is solvent in ether in the world at the place, for the listed
holders and positions. For the first instruction of a call, that is the world the call starts in,
whether or not the call, the frames around it or the transaction then succeed. -/
theorem v4_solvent_at_reached_ether {hist : History} (forks : UnderManagerForks hist)
    {freshAt : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (fits : EtherFitsFrom hist (freshAt + 1))
    {S₀ listed : List Bytes} (seeds : ∀ x ∈ managerHashed hist, x ∈ S₀)
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {ctx : BlockContext} (noGas : ctx.rules.stateGas = none)
    {ops : List BodyOperation} {start : Body.InterimResult}
    (atEnd : start.state = hist.now.state)
    (noRewards : ∀ op ∈ ops, NotReward op)
    (budget : totalEther hist.now.state + (ops.map opW).sum < 2 ^ 256)
    {ran : Body.RecordedResult} (executed : Body.runRecorded ctx start ops = .ok ran)
    (rootsOK : ∀ root ∈ ran.executions, RootEntry root)
    (hashed : HashedAmong S₀ (ran.executions.map executionDid))
    {output : BlockOutput} {tx : Jaune.Transaction} {index : Nat}
    {admitted : Transaction.Admitted}
    (admits : Transaction.admit ctx ran.final.state output tx index = .ok admitted)
    {prepared : Transaction.Prepared}
    (prepares : Transaction.prepare ctx ran.final.state admitted tx = .ok prepared)
    (fitsWord : totalEther prepared.input.checkpoint.world.state < 2 ^ 256)
    {f : Frame} {refund : Nat}
    (framed : TopLevel.prepare prepared.input = .ok (.frame f.message f.checkpoint refund))
    {execution : TopLevel.Execution} (entered : f.topLevelExecution? = some execution)
    (rootOK : RootEntry execution) {before : List Item} {n : Frame.Run.Node}
    (reached : ReachedOutside manager ⟨execution.running, execution.outcome, execution.run⟩
      before n)
    (hashedBefore : HashedAmong S₀ before)
    {holders : Finset Address} {positions : Finset Pos}
    (listedIn : ∀ x ∈ listedPre 0 holders positions, x ∈ S₀ ++ listed) :
    SolventInEther (nodeWorldN n) holders positions := by
  obtain ⟨state, locked⟩ := v4_ether_at_reached forks fresh fits seeds apart noGas atEnd
    noRewards budget executed rootsOK hashed admits prepares fitsWord framed entered rootOK
    reached hashedBefore
  exact state.coveredAt.solvent_of_locked (Int.le_refl 0) locked listedIn

/-! ## 5. In the shape of a block in progress

The same two statements, with the premises as a statement about a block in progress has them:
the block's system calls at its start and its earlier transactions as two recorded runs, the
ether in existence bounded where the history ends and where the transaction lands, and the seeds
holding what the manager hashed in the history, in the block so far and in everything the
transaction's call tried. -/

/-- **Seeds that hold what the manager hashed in everything a frame tried hold every hash that
stood before a place reached in it.** -/
theorem reachedOutside_hashedAmong {S₀ : List Bytes} {F n : Frame.Run.Node} {before : List Item}
    (reached : ReachedOutside manager F before n)
    (holds : ∀ x ∈ hashedIn (tried F.run), x ∈ S₀) : HashedAmong S₀ before := by
  intro item seen pre hashed
  cases item with
  | step b => exact holds pre (List.mem_filterMap.mpr ⟨_, reached.steps_tried b seen, hashed⟩)
  | call made inside after => cases hashed

/-- **Solvency for a token where a call of unknown fate starts in the next transaction of a block
in progress, by the rules.** A block without state gas is in progress on a history that meets the
premises of `v4_solvent_by_rules_headline` through its last block: its system calls and earlier
transactions have run, and the token keeps the rules along what they did. Its next transaction is
prepared and its call enters code. A place is reached from the call's first instruction with no
frame of the manager in progress, and the token keeps the rules from where the transaction lands,
along what stood before the place, to the world there. Then the manager is solvent in the token
in that world, for the listed holders and positions, and locked: whatever the frames in progress
and the transaction then do. -/
theorem v4_solvent_in_next_transaction_by_rules {hist : History} (forks : UnderManagerForks hist)
    {B : RuleBook} {freshAt : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (obeys : ObeysRules B hist freshAt (hist.runs.length - 1))
    {block : BlockContext} (noGas : block.rules.stateGas = none)
    {pre : Body.RecordedResult}
    (preRan : Body.runRecorded block (.init hist.now.state) (Body.preExecutionOperations block) =
      .ok pre)
    {earlier : List Jaune.Transaction} {txs : Body.RecordedResult}
    (txsRan : Body.runRecorded block pre.final (Body.transactionOperations earlier) = .ok txs)
    (rootsOK : ∀ root ∈ pre.executions ++ txs.executions, RootEntry root)
    (rules : RulesOver B (stateWorld hist.now.state)
      ((pre.executions ++ txs.executions).map executionDid) (stateWorld txs.final.state))
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    (prepares : Transaction.prepare block txs.final.state admitted tx = .ok prepared)
    {f : Frame} {refund : Nat}
    (framed : TopLevel.prepare prepared.input = .ok (.frame f.message f.checkpoint refund))
    {execution : TopLevel.Execution} (entered : f.topLevelExecution? = some execution)
    (rootOK : RootEntry execution)
    {S₀ listed : List Bytes} (seeds : ∀ x ∈ managerHashed hist, x ∈ S₀)
    (soFar : ∀ x ∈ hashedIn ((pre.executions ++ txs.executions).map executionDid), x ∈ S₀)
    (inCall : ∀ x ∈ hashedIn (tried execution.run), x ∈ S₀)
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {before : List Item} {n : Frame.Run.Node}
    (reached : ReachedOutside manager ⟨execution.running, execution.outcome, execution.run⟩
      before n)
    (rulesToPlace : RulesOver B (stateWorld txs.final.state) before (nodeWorldN n))
    {holders : Finset Address} {positions : Finset Pos}
    (listedIn : ∀ x ∈ listedPre B.token.addr holders positions, x ∈ S₀ ++ listed) :
    Solvent B.token (nodeWorldN n) holders positions ∧ Locked (nodeWorldN n) := by
  have joined := runRecorded_joined preRan txsRan
  have calls := executions_joined pre txs
  obtain ⟨state, locked, -⟩ := v4_token_at_reached_by_rules forks fresh obeys seeds apart noGas
    (start := .init hist.now.state) rfl joined (by rw [calls]; exact rootsOK)
    (by rw [calls]; exact hashedAmong_of_hashedIn soFar) (by rw [calls]; exact rules) prepares
    framed entered rootOK reached (reachedOutside_hashedAmong reached inCall) rulesToPlace
  exact ⟨state.coveredAt.solvent_of_locked (Int.le_refl 0) locked listedIn, locked⟩

/-- **Solvency in ether where a call of unknown fate starts in the next transaction of a block in
progress.** A block without state gas is in progress on a history that meets the premises of
`v4_solvent_ether_headline`: its system calls and earlier transactions have run. Its next
transaction is admitted and prepared and its call enters code. The ether in existence fits in a
word where the history ends and where the transaction lands. A place is reached from the call's
first instruction with no frame of the manager in progress. Then the manager is solvent in ether
in the world there, for the listed holders and positions, and locked: whatever the frames in
progress and the transaction then do. -/
theorem v4_solvent_in_next_transaction_ether {hist : History} (forks : UnderManagerForks hist)
    {freshAt : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (fits : EtherFitsFrom hist (freshAt + 1))
    (totalNow : totalEther hist.now.state < 2 ^ 256)
    {block : BlockContext} (noGas : block.rules.stateGas = none)
    {pre : Body.RecordedResult}
    (preRan : Body.runRecorded block (.init hist.now.state) (Body.preExecutionOperations block) =
      .ok pre)
    {earlier : List Jaune.Transaction} {txs : Body.RecordedResult}
    (txsRan : Body.runRecorded block pre.final (Body.transactionOperations earlier) = .ok txs)
    (rootsOK : ∀ root ∈ pre.executions ++ txs.executions, RootEntry root)
    (totalLanding : totalEther txs.final.state < 2 ^ 256)
    {output : BlockOutput} {tx : Jaune.Transaction} {index : Nat}
    {admitted : Transaction.Admitted}
    (admits : Transaction.admit block txs.final.state output tx index = .ok admitted)
    {prepared : Transaction.Prepared}
    (prepares : Transaction.prepare block txs.final.state admitted tx = .ok prepared)
    {f : Frame} {refund : Nat}
    (framed : TopLevel.prepare prepared.input = .ok (.frame f.message f.checkpoint refund))
    {execution : TopLevel.Execution} (entered : f.topLevelExecution? = some execution)
    (rootOK : RootEntry execution)
    {S₀ listed : List Bytes} (seeds : ∀ x ∈ managerHashed hist, x ∈ S₀)
    (soFar : ∀ x ∈ hashedIn ((pre.executions ++ txs.executions).map executionDid), x ∈ S₀)
    (inCall : ∀ x ∈ hashedIn (tried execution.run), x ∈ S₀)
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {before : List Item} {n : Frame.Run.Node}
    (reached : ReachedOutside manager ⟨execution.running, execution.outcome, execution.run⟩
      before n)
    {holders : Finset Address} {positions : Finset Pos}
    (listedIn : ∀ x ∈ listedPre 0 holders positions, x ∈ S₀ ++ listed) :
    SolventInEther (nodeWorldN n) holders positions ∧ Locked (nodeWorldN n) := by
  have joined := runRecorded_joined preRan txsRan
  have calls := executions_joined pre txs
  obtain ⟨noRewards, paysNothing⟩ := operationsSoFar_facts block earlier
  obtain ⟨state, locked⟩ := v4_ether_at_reached forks fresh fits seeds apart noGas
    (start := .init hist.now.state) rfl noRewards (by rw [paysNothing]; exact totalNow) joined
    (by rw [calls]; exact rootsOK) (by rw [calls]; exact hashedAmong_of_hashedIn soFar) admits
    prepares (lt_of_le_of_lt (transaction_prepare_total prepares) totalLanding) framed entered
    rootOK reached (reachedOutside_hashedAmong reached inCall)
  exact ⟨state.coveredAt.solvent_of_locked (Int.le_refl 0) locked listedIn, locked⟩

end Blanc.V4.Headline

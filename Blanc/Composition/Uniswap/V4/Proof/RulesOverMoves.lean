import Blanc.Composition.Uniswap.V4.Headline.Withdrawal
import Blanc.Chain.FrameFacts
import Blanc.Chain.CallFreeKeeps
import Blanc.Chain.ScanFramesFacts

/-!
# The token's rules along a stretch the two contracts' frames ran

`RulesOver B start items finish` asks rules 2 to 7 of every change of world along `items` and of
every call in it. This module produces it for a stretch that frames of the manager or the
position manager ran (`Lp.Ours`), given the rules over each call they made to outside code:

* `MoveOK`: rules 2, 3, 5 and 6 of one change of world; `MoveOK.of_kept` for a change that keeps
  the storage of every account the rule book reads (`KeptOn`), whatever call is in use;
* `RulesOver.moveOK`, `RulesOver.of_moves`: `RulesOver` is `MoveOK` of each change of world
  (`movesOver`) and rules 4 and 7 of each call;
* `movesOK_did`: along what a frame of either contract did (`did`), every change of world is
  `MoveOK`, given that each call either contract's frames made to outside code keeps the rules
  over itself (as `KeepsRulesInside` gives) and leaves the read accounts protected, and the
  change to the frame's first world is `MoveOK`. The frames' own instructions keep every account
  other than the one they run as (`step_keeps`, `enter_keeps`), and the read accounts are none of
  the two contracts;
* `callRules_of_ownCalls`: rules 4 and 7 of every call in a list from those of the calls either
  contract made (`ownCalls`) and the rules over each call to outside code;
* `RulesOver.of_prefix`: the two together, for a prefix of a frame's run.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-! ### One change of world -/

/-- **The accounts a rule book reads**: those of the token's balances and of its allowances. -/
def _root_.Blanc.V4.RuleBook.readAccounts (B : RuleBook) : List Address := B.token.reads ++ B.allowanceReads

/-- **Rules 2, 3, 5 and 6 of one change of world.** -/
def MoveOK (B : RuleBook) (m : Move) : Prop :=
  FallsOnlyInUse B m ∧ AllowanceGrowsOnlyByManager B m ∧ OtherCallsKeepBalance B m ∧
    ManagerCallsRaiseNoAllowance B m

/-- **Every account in `acc` keeps its storage, transient storage, code and nonce.** -/
def KeptOn (acc : List Address) (w w' : World) : Prop := ∀ a ∈ acc, AccountKept a w w'

/-- **Every account in `acc` is protected** (has a nonce or code). -/
def ProtOn (acc : List Address) (w : World) : Prop := ∀ a ∈ acc, w.state.Protected a

theorem _root_.Blanc.Chain.AccountKept.refl' (a : Address) (w : World) : AccountKept a w w := ⟨rfl, rfl, rfl, rfl⟩

theorem _root_.Blanc.Chain.AccountKept.symm' {a : Address} {w w' : World} (h : AccountKept a w w') : AccountKept a w' w :=
  ⟨h.storage.symm, h.transient.symm, h.code.symm, h.nonce.symm⟩

theorem _root_.Blanc.Chain.AccountKept.trans' {a : Address} {w₁ w₂ w₃ : World} (h₁ : AccountKept a w₁ w₂)
    (h₂ : AccountKept a w₂ w₃) : AccountKept a w₁ w₃ :=
  ⟨h₂.storage.trans h₁.storage, h₂.transient.trans h₁.transient, h₂.code.trans h₁.code,
    h₂.nonce.trans h₁.nonce⟩

theorem KeptOn.refl (acc : List Address) (w : World) : KeptOn acc w w :=
  fun a _ => AccountKept.refl' a w

theorem KeptOn.symm {acc : List Address} {w w' : World} (h : KeptOn acc w w') : KeptOn acc w' w :=
  fun a m => (h a m).symm'

theorem KeptOn.trans {acc : List Address} {w₁ w₂ w₃ : World} (h₁ : KeptOn acc w₁ w₂)
    (h₂ : KeptOn acc w₂ w₃) : KeptOn acc w₁ w₃ := fun a m => (h₁ a m).trans' (h₂ a m)

theorem ProtOn.of_kept {acc : List Address} {w w' : World} (h : KeptOn acc w w') (p : ProtOn acc w) :
    ProtOn acc w' := by
  intro a m
  have hp := p a m
  unfold State.Protected at hp ⊢
  rw [(h a m).code, (h a m).nonce]
  exact hp

/-- Where the read accounts are kept, the balances and allowances are the same. -/
theorem KeptOn.observed {B : RuleBook} {w w' : World} (h : KeptOn B.readAccounts w w') :
    B.token.balance w' = B.token.balance w ∧ B.allowance w' = B.allowance w :=
  ⟨B.token.balance_local w' w fun a m k => by
      rw [(h a (List.mem_append_left _ m)).storage],
    B.allowance_local w' w fun a m k => by
      rw [(h a (List.mem_append_right _ m)).storage]⟩

/-- **A change of world that keeps the balances and allowances keeps rules 2, 3, 5 and 6**,
whatever call is in use. -/
theorem MoveOK.of_same {B : RuleBook} {w w' : World} {use : Option Call}
    (bal : B.token.balance w' = B.token.balance w) (al : B.allowance w' = B.allowance w) :
    MoveOK B ⟨w, w', use⟩ := by
  refine ⟨fun fall => ?_, fun s grow => ?_, fun _ _ _ _ _ => ?_, fun _ _ s _ _ => ?_⟩
  · have f : B.token.balance w' manager < B.token.balance w manager := fall
    rw [bal] at f
    exact absurd f (Nat.lt_irrefl _)
  · have g : B.allowance w manager s < B.allowance w' manager s := grow
    rw [al] at g
    exact absurd g (Nat.lt_irrefl _)
  · show B.token.balance w manager ≤ B.token.balance w' manager
    rw [bal]
  · show B.allowance w' manager s ≤ B.allowance w manager s
    rw [al]

theorem MoveOK.of_kept {B : RuleBook} {w w' : World} {use : Option Call}
    (h : KeptOn B.readAccounts w w') : MoveOK B ⟨w, w', use⟩ :=
  MoveOK.of_same h.observed.1 h.observed.2

/-- A change of world ending where the balances and allowances are those of another world keeps
the rules as the change to that world does. -/
theorem MoveOK.after_same {B : RuleBook} {w a a' : World} {use : Option Call}
    (h : MoveOK B ⟨w, a, use⟩) (bal : B.token.balance a' = B.token.balance a)
    (al : B.allowance a' = B.allowance a) : MoveOK B ⟨w, a', use⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun fall => h1 ?_, fun s grow => h2 s ?_, fun made role inUse call kind => ?_,
    fun made role s inUse call => ?_⟩
  · have f : B.token.balance a' manager < B.token.balance w manager := fall
    rw [bal] at f
    exact f
  · have g : B.allowance w manager s < B.allowance a' manager s := grow
    rw [al] at g
    exact g
  · have k : B.token.balance w manager ≤ B.token.balance a manager := h3 made role inUse call kind
    show B.token.balance w manager ≤ B.token.balance a' manager
    rw [bal]
    exact k
  · have k : B.allowance a manager s ≤ B.allowance w manager s := h4 made role s inUse call
    show B.allowance a' manager s ≤ B.allowance w manager s
    rw [al]
    exact k

/-! ### The changes of world along a list -/

theorem movesFrom_nil (tok : Address) (use : Option Call) (w : World) :
    movesFrom tok use w [] = ([], w) := by
  rw [movesFrom]

theorem movesFrom_step (tok : Address) (use : Option Call) (w : World) (b : Frame.Running)
    (rest : List Item) :
    movesFrom tok use w (.step b :: rest) =
      (⟨w, b.state.world, use⟩ :: (movesFrom tok use b.state.world rest).1,
        (movesFrom tok use b.state.world rest).2) := by
  rw [movesFrom]

theorem movesFrom_call (tok : Address) (use : Option Call) (w : World) (made : Call)
    (inside : List Item) (after : World) (rest : List Item) :
    movesFrom tok use w (.call made inside after :: rest) =
      (⟨w, made.start, use⟩ ::
          (movesFrom tok (if entersToken tok made then some made else use) made.start inside).1 ++
          ⟨(movesFrom tok (if entersToken tok made then some made else use) made.start inside).2,
            after, use⟩ :: (movesFrom tok use after rest).1,
        (movesFrom tok use after rest).2) := by
  rw [movesFrom]

theorem movesOver_eq (tok : Address) (start : World) (items : List Item) (finish : World) :
    movesOver tok start items finish =
      (movesFrom tok none start items).1 ++ [⟨(movesFrom tok none start items).2, finish, none⟩] := by
  rw [movesOver]

/-- `RulesOver` gives rules 2, 3, 5 and 6 of each change of world along the stretch. -/
theorem RulesOver.moveOK {B : RuleBook} {start finish : World} {items : List Item}
    (rules : RulesOver B start items finish) :
    ∀ m ∈ movesOver B.token.addr start items finish, MoveOK B m :=
  fun m member => ⟨rules.debitBy m member, rules.approveBy m member, rules.othersSafe m member,
    rules.noAllowRaise m member⟩

/-- **`RulesOver` from its parts**: rules 2, 3, 5 and 6 of each change of world, and rules 4 and 7
of each call. -/
theorem RulesOver.of_moves {B : RuleBook} {start finish : World} {items : List Item}
    (moves : ∀ m ∈ movesOver B.token.addr start items finish, MoveOK B m)
    (calls : ∀ made inside after, Item.call made inside after ∈ everywhere items →
      TransferTakesAtMost B made inside after ∧ BalanceAnsweredTruly B made) :
    RulesOver B start items finish :=
  { debitBy := fun m member => (moves m member).1
    approveBy := fun m member => (moves m member).2.1
    transferMost := fun made inside after member => (calls made inside after member).1
    othersSafe := fun m member => (moves m member).2.2.1
    noAllowRaise := fun m member => (moves m member).2.2.2
    balanceTrue := fun made inside after member => (calls made inside after member).2 }

/-- Over one call, `RulesOver` gives the changes of world inside it and the one back to its
caller. -/
theorem RulesOver.callMoves {B : RuleBook} {made : Call} {inside : List Item} {after : World}
    (rules : RulesOver B made.start [.call made inside after] after) :
    let inner := movesFrom B.token.addr
      (if entersToken B.token.addr made then some made else none) made.start inside
    (∀ m ∈ inner.1, MoveOK B m) ∧ MoveOK B ⟨inner.2, after, none⟩ := by
  intro inner
  have moves := rules.moveOK
  rw [movesOver_eq, movesFrom_call, movesFrom_nil] at moves
  refine ⟨fun m member => moves m ?_, moves _ ?_⟩
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ member))
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_cons_self ..)))

/-! ### The calls either contract made -/

theorem callsAmong_ownCalls_step (b : Frame.Running) (rest : List Item) :
    callsAmong (ownCalls (.step b :: rest)) = callsAmong (ownCalls rest) := by
  rw [ownCalls]

open Classical in
theorem callsAmong_ownCalls_call (made : Call) (inside : List Item) (after : World)
    (rest : List Item) :
    callsAmong (ownCalls (.call made inside after :: rest)) =
      ⟨made, inside, after⟩ :: ((callsAmong (if Lp.Ours made.message.context then ownCalls inside
        else [])) ++ callsAmong (ownCalls rest)) := by
  rw [ownCalls]
  simp only [callsAmong, List.filterMap_cons, List.filterMap_append]

open Classical in
/-- **A call the two contracts made, in what was kept, is one they made in what was tried
following their own frames**: each call among `ownCalls` of `keeping` with no callee followed is
one among `ownCalls` of `keeping Lp.Ours`, with the same call and world after, and, for a call to
outside code, the same list inside (a call to outside code keeps what its code did, in both, only
when it succeeded). -/
theorem callsAmong_ownCalls_keeping_ours : ∀ (L : List Item) (c : CallMade),
    c ∈ callsAmong (ownCalls (keeping (fun _ => False) L)) →
    ∃ c' ∈ callsAmong (ownCalls (keeping Lp.Ours L)), c'.call = c.call ∧ c'.after = c.after ∧
      (¬ Lp.Ours c.call.message.context → c'.inside = c.inside)
  | [], c, h => by rw [keeping, ownCalls] at h; cases h
  | .step b :: rest, c, h => by
    rw [keeping, callsAmong_ownCalls_step] at h
    obtain ⟨c', m, e⟩ := callsAmong_ownCalls_keeping_ours rest c h
    exact ⟨c', by rw [keeping, callsAmong_ownCalls_step]; exact m, e⟩
  | .call made inside after :: rest, c, h => by
    rw [keeping, callsAmong_ownCalls_call, ite_eq_right (fun f => f)] at h
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨⟨made, if Lp.Ours made.message.context then keeping Lp.Ours inside
          else if succeeded made.result = true then keeping (fun _ => False) inside else [], after⟩,
        by rw [keeping, callsAmong_ownCalls_call]; exact List.mem_cons_self, rfl, rfl,
        fun no => ite_eq_right no⟩
    rcases List.mem_append.mp h with h | h
    · by_cases ours : Lp.Ours made.message.context
      · rw [ite_eq_left ours] at h
        by_cases ok : succeeded made.result = true
        · rw [ite_eq_left ok] at h
          obtain ⟨c', m, e⟩ := callsAmong_ownCalls_keeping_ours inside c h
          refine ⟨c', ?_, e⟩
          rw [keeping, callsAmong_ownCalls_call, ite_eq_left ours, ite_eq_left ours]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ m)
        · rw [ite_eq_right ok, ownCalls] at h
          cases h
      · rw [ite_eq_right ours] at h
        cases h
    · obtain ⟨c', m, e⟩ := callsAmong_ownCalls_keeping_ours rest c h
      refine ⟨c', ?_, e⟩
      rw [keeping, callsAmong_ownCalls_call]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ m)
termination_by L => sizeOf L

/-- **What a frame's end leaves**: from the last world of the changes along what it did, the change
to where it stopped, or to the world it finished in, keeps the rules, and there the read accounts
are protected. -/
def EndOK (B : RuleBook) (last : World) : Frame.Run.End → Prop
  | .at m => MoveOK B ⟨last, m.state.world, none⟩ ∧ ProtOn B.readAccounts m.state.world
  | .exit out => ∀ x, out = .ok x → Frame.rawFinished out = true →
      MoveOK B ⟨last, x.state.world, none⟩ ∧ ProtOn B.readAccounts x.state.world

/-- What one call either contract's frames made must give `movesOK_did`: it is a call, or goes to
none of the read accounts; and, to outside code, it keeps the rules over itself and leaves the
read accounts protected. -/
def OwnCallOK (B : RuleBook) (c : CallMade) : Prop :=
  (c.call.message.kind = .call ∨ ∀ a ∈ B.readAccounts, c.call.message.context.recipient ≠ a) ∧
    (¬ Lp.Ours c.call.message.context →
      RulesOver B c.call.start [.call c.call c.inside c.after] c.after ∧
        ProtOn B.readAccounts c.after)

private theorem kept_step_next {B : RuleBook} {r : Frame.Running} {pc : Nat} {state : Frame.State}
    (away : ∀ a ∈ B.readAccounts, r.context.recipient ≠ a) (prot : ProtOn B.readAccounts r.state.world)
    (hs : step r = .ok (.next pc state)) : KeptOn B.readAccounts r.state.world state.world :=
  fun a m => step_keeps a r _ (away a m) (prot a m) hs

private theorem kept_spawn {B : RuleBook} {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (away : ∀ a ∈ B.readAccounts, r.context.recipient ≠ a) (prot : ProtOn B.readAccounts r.state.world)
    (hs : step r = .ok (.spawn f p pc)) : KeptOn B.readAccounts r.state.world f.checkpoint.world :=
  fun a m => step_keeps a r _ (away a m) (prot a m) hs

/-- **Along what a frame of either contract did, every change of world keeps rules 2, 3, 5 and
6**, given the change to its first world, that the read accounts are protected there and are
none of the two contracts, and `OwnCallOK` of each call either contract's frames made. -/
theorem movesOK_did (B : RuleBook) (tokOut : B.token.addr ≠ manager ∧ B.token.addr ≠ Posm.addr)
    (accOut : ∀ a ∈ B.readAccounts, a ≠ manager ∧ a ≠ Posm.addr)
    {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) :
    ∀ w, Lp.Ours r.context → ProtOn B.readAccounts r.state.world →
      MoveOK B ⟨w, r.state.world, none⟩ →
      (∀ c ∈ callsAmong (ownCalls (did t)), OwnCallOK B c) →
      (∀ m ∈ (movesFrom B.token.addr none w (did t)).1, MoveOK B m) ∧
        EndOK B (movesFrom B.token.addr none w (did t)).2 e := by
  have awayOf : ∀ {ctx : CallContext}, Lp.Ours ctx → ∀ a ∈ B.readAccounts, ctx.recipient ≠ a := by
    intro ctx ours a m same
    rcases ours with ⟨rec, _⟩ | ⟨rec, _⟩
    · exact (accOut a m).1 (same.symm.trans rec)
    · exact (accOut a m).2 (same.symm.trans rec)
  have notEnters : ∀ (made : Call), Lp.Ours made.message.context →
      entersToken B.token.addr made = false := by
    intro made ours
    unfold entersToken
    cases made.message.kind with
    | call =>
      refine decide_eq_false fun ⟨_, rec, _⟩ => ?_
      rcases ours with ⟨mrec, _⟩ | ⟨mrec, _⟩
      · exact tokOut.1 (rec.symm.trans mrec)
      · exact tokOut.2 (rec.symm.trans mrec)
    | create => rfl
  induction t with
  | stop r =>
    intro w _ prot first _
    rw [did, movesFrom_nil]
    exact ⟨fun m member => (by cases member), first, prot⟩
  | @halt r out hs =>
    intro w ours prot first _
    rw [did, movesFrom_step, movesFrom_nil]
    refine ⟨fun m member => ?_, fun x hx _ => ?_⟩
    · rcases List.mem_cons.mp member with rfl | member
      · exact first
      · cases member
    · subst hx
      have kept : KeptOn B.readAccounts r.state.world x.state.world :=
        fun a m => step_keeps a r (.exit x) (awayOf ours a m) (prot a m) hs
      exact ⟨MoveOK.of_kept kept, prot.of_kept kept⟩
  | @next r pc state e hs rest ih =>
    intro w ours prot first calls
    rw [did, movesFrom_step]
    have kept := kept_step_next (awayOf ours) prot hs
    obtain ⟨moves, last⟩ := ih r.state.world ours (prot.of_kept kept) (MoveOK.of_kept kept)
      (fun c member => calls c (by rw [did, callsAmong_ownCalls_step]; exact member))
    refine ⟨fun m member => ?_, last⟩
    rcases List.mem_cons.mp member with rfl | member
    · exact first
    · exact moves m member
  | @callDone r f pending pc res state e hs hen hres rest ih =>
    intro w ours prot first calls
    have callsEq := callsAmong_ownCalls_call ⟨some r.context, f.message, false, f.enteredWorld, res⟩
      [] state.world (did rest)
    rw [did, callsAmong_ownCalls_step, callsEq] at calls
    have own := calls _ (List.mem_cons_self ..)
    rw [did, movesFrom_step, movesFrom_call, movesFrom_nil]
    have toCheckpoint := kept_spawn (awayOf ours) prot hs
    have protCp : ProtOn B.readAccounts f.checkpoint.world := prot.of_kept toCheckpoint
    have toEntered : KeptOn B.readAccounts f.checkpoint.world f.enteredWorld := by
      intro a m
      unfold Frame.enteredWorld
      cases kind : f.message.kind with
      | call => exact AccountKept.refl' a _
      | create =>
        rcases own.1 with isCall | away
        · change f.message.kind = .call at isCall
          rw [kind] at isCall
          cases isCall
        · exact createSetUp_kept (away a m)
    have toState : KeptOn B.readAccounts f.checkpoint.world state.world := by
      obtain ⟨x, rfl, world⟩ := resumeCaller_ok_world hres
      rw [world]
      cases x with
      | success o g meters w' sub tr =>
        intro a m
        exact (enter_keeps a f (protCp a m) (by
          rcases own.1 with isCall | away
          · exact Or.inl isCall
          · exact Or.inr (away a m))).2 o g meters w' sub tr hen
      | revert => exact KeptOn.refl _ _
      | halt => exact KeptOn.refl _ _
    have protState : ProtOn B.readAccounts state.world := protCp.of_kept toState
    obtain ⟨moves, last⟩ := ih state.world ours protState (MoveOK.of_kept (KeptOn.refl _ _))
      (fun c member => calls c (List.mem_cons_of_mem _ (List.mem_append_right _ member)))
    refine ⟨fun m member => ?_, last⟩
    rcases List.mem_cons.mp member with rfl | member
    · exact first
    rcases List.mem_cons.mp member with rfl | member
    · exact MoveOK.of_kept (toCheckpoint.trans toEntered)
    rcases List.mem_append.mp member with member | member
    · cases member
    rcases List.mem_cons.mp member with rfl | member
    · exact MoveOK.of_kept (toEntered.symm.trans toState)
    · exact moves m member
  | @callRan r f pending pc cr raw state e hs hen child hres rest ihChild ihRest =>
    intro w ours prot first calls
    have callsEq := callsAmong_ownCalls_call
      ⟨some r.context, f.message, true, cr.state.world, raw >>= settle f⟩
      (if succeeded (raw >>= settle f) then did child else []) state.world (did rest)
    rw [did, callsAmong_ownCalls_step, callsEq] at calls
    have own := calls _ (List.mem_cons_self ..)
    rw [did, movesFrom_step, movesFrom_call]
    have toCheckpoint := kept_spawn (awayOf ours) prot hs
    have protCp : ProtOn B.readAccounts f.checkpoint.world := prot.of_kept toCheckpoint
    have toEntered : KeptOn B.readAccounts f.checkpoint.world cr.state.world := by
      intro a m
      exact (enter_keeps a f (protCp a m) (by
        rcases own.1 with isCall | away
        · exact Or.inl isCall
        · exact Or.inr (away a m))).1 cr hen
    have protEntered : ProtOn B.readAccounts cr.state.world := protCp.of_kept toEntered
    -- The call, and where its caller resumes.
    have inner : (∀ m ∈ (movesFrom B.token.addr
          (if entersToken B.token.addr ⟨some r.context, f.message, true, cr.state.world,
            raw >>= settle f⟩ then some ⟨some r.context, f.message, true, cr.state.world,
            raw >>= settle f⟩ else none) cr.state.world
          (if succeeded (raw >>= settle f) then did child else [])).1, MoveOK B m) ∧
        MoveOK B ⟨(movesFrom B.token.addr
          (if entersToken B.token.addr ⟨some r.context, f.message, true, cr.state.world,
            raw >>= settle f⟩ then some ⟨some r.context, f.message, true, cr.state.world,
            raw >>= settle f⟩ else none) cr.state.world
          (if succeeded (raw >>= settle f) then did child else [])).2, state.world, none⟩ ∧
        ProtOn B.readAccounts state.world := by
      by_cases outside : Lp.Ours f.message.context
      · have enters := notEnters ⟨some r.context, f.message, true, cr.state.world,
          raw >>= settle f⟩ outside
        rw [enters]
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨x, resumed, world⟩ := resumeCaller_ok_world hres
        by_cases ok : succeeded (raw >>= settle f) = true
        · rw [ite_eq_left ok]
          have commits : Frame.settlementCommits f raw = true := by
            unfold Frame.settlementCommits
            unfold succeeded at ok
            revert ok
            cases raw >>= settle f with
            | error => intro ok; cases ok
            | ok result => cases result <;> intro ok <;> first | rfl | cases ok
          obtain ⟨o, g, meters, w', sub, tr, settled⟩ := Frame.settlementCommits_iff.mp commits
          have finished := Frame.finished_of_settlementCommits commits
          obtain ⟨xe, rfl⟩ : ∃ xe, raw = .ok xe := by
            cases raw with
            | error => cases finished
            | ok xe => exact ⟨xe, rfl⟩
          have settledE : settle f xe = .ok (.success o g meters w' sub tr) := settled
          rw [settled] at resumed
          cases resumed
          have toResumed : KeptOn B.readAccounts xe.state.world state.world := by
            intro a m
            rw [world]
            exact (settle_world settledE).2 a (by
              rcases own.1 with isCall | away
              · exact Or.inl isCall
              · exact Or.inr (away a m))
          have childOurs : Lp.Ours cr.context := by rw [enter_run_context hen]; exact outside
          obtain ⟨moves, last⟩ := ihChild cr.state.world childOurs protEntered
            (MoveOK.of_kept (KeptOn.refl _ _)) (fun c member => calls c (by
              refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
              rw [ite_eq_left outside, ite_eq_left ok]
              exact member))
          obtain ⟨endOK, endProt⟩ := last xe rfl finished
          exact ⟨fun m member => moves m member,
            MoveOK.after_same endOK toResumed.observed.1 toResumed.observed.2,
            endProt.of_kept toResumed⟩
        · rw [ite_eq_right ok, movesFrom_nil]
          have atCheckpoint : state.world = f.checkpoint.world := by
            rw [world]
            cases x with
            | success o g meters w' sub tr =>
              exfalso
              rw [resumed] at ok
              exact ok rfl
            | revert => rfl
            | halt => rfl
          have kc : KeptOn B.readAccounts cr.state.world state.world := by
            rw [atCheckpoint]
            exact toEntered.symm
          exact ⟨fun m member => (by cases member), MoveOK.of_kept kc, protEntered.of_kept kc⟩
      · obtain ⟨rules, protAfter⟩ := own.2 outside
        have moves := RulesOver.callMoves rules
        exact ⟨moves.1, moves.2, protAfter⟩
    obtain ⟨innerMoves, closing, protState⟩ := inner
    obtain ⟨moves, last⟩ := ihRest state.world ours protState (MoveOK.of_kept (KeptOn.refl _ _))
      (fun c member => calls c (List.mem_cons_of_mem _ (List.mem_append_right _ member)))
    refine ⟨fun m member => ?_, last⟩
    rcases List.mem_cons.mp member with rfl | member
    · exact first
    rcases List.mem_cons.mp member with rfl | member
    · exact MoveOK.of_kept (toCheckpoint.trans toEntered)
    rcases List.mem_append.mp member with member | member
    · exact innerMoves m member
    rcases List.mem_cons.mp member with rfl | member
    · exact closing
    · exact moves m member
  | @callDoneEnd r f pending pc res out hs hen hres =>
    intro w _ _ first _
    rw [did, movesFrom_step, movesFrom_nil]
    refine ⟨fun m member => ?_, fun x _ finished => ?_⟩
    · rcases List.mem_cons.mp member with rfl | member
      · exact first
      · cases member
    · rw [resumeCaller_error_raw hres] at finished
      cases finished
  | @callRanEnd r f pending pc cr raw out hs hen child hres =>
    intro w _ _ first _
    rw [did, movesFrom_step, movesFrom_nil]
    refine ⟨fun m member => ?_, fun x _ finished => ?_⟩
    · rcases List.mem_cons.mp member with rfl | member
      · exact first
      · cases member
    · rw [resumeCaller_error_raw hres] at finished
      cases finished

/-- **Rules 4 and 7 of every call in a list**, from those of each call either contract made and the
rules over each call either contract made to outside code (which cover what that code did). -/
theorem callRules_of_ownCalls (B : RuleBook) :
    ∀ L : List Item, (∀ c ∈ callsAmong (ownCalls L),
      (¬ Lp.Ours c.call.message.context →
        RulesOver B c.call.start [.call c.call c.inside c.after] c.after) ∧
      TransferTakesAtMost B c.call c.inside c.after ∧ BalanceAnsweredTruly B c.call) →
      ∀ made inside after, Item.call made inside after ∈ everywhere L →
        TransferTakesAtMost B made inside after ∧ BalanceAnsweredTruly B made
  | [], _, _, _, _, member => by rw [everywhere] at member; cases member
  | .step b :: rest, own, made, inside, after, member => by
    rw [everywhere] at member
    rcases List.mem_cons.mp member with same | member
    · cases same
    · exact callRules_of_ownCalls B rest
        (fun c m => own c (by rw [callsAmong_ownCalls_step]; exact m)) made inside after member
  | .call m i a :: rest, own, made, inside, after, member => by
    rw [callsAmong_ownCalls_call] at own
    rw [everywhere] at member
    rcases List.mem_cons.mp member with same | member
    · cases same
      exact (own _ (List.mem_cons_self ..)).2
    rcases List.mem_append.mp member with member | member
    · by_cases ours : Lp.Ours m.message.context
      · refine callRules_of_ownCalls B i (fun c mem => own c ?_) made inside after member
        refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
        rw [ite_eq_left ours]
        exact mem
      · have rules := (own _ (List.mem_cons_self ..)).1 ours
        have nested : Item.call made inside after ∈ everywhere [Item.call m i a] := by
          rw [everywhere]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ member)
        exact ⟨rules.transferMost made inside after nested, rules.balanceTrue made inside after nested⟩
    · exact callRules_of_ownCalls B rest
        (fun c mem => own c (List.mem_cons_of_mem _ (List.mem_append_right _ mem)))
        made inside after member
termination_by L => sizeOf L

/-- **The token's rules along a prefix of a frame of either contract**, from the world `start`
to where the prefix stops: from the rules to the frame's first world (`toStart`, as
`KeepsRulesToCall` gives for the transaction's own call), that the read accounts are protected
there and are none of the two contracts, and, of each call either contract's frames made along
the prefix, `OwnCallOK` and rules 4 and 7. -/
theorem RulesOver.of_prefix (B : RuleBook)
    (tokOut : B.token.addr ≠ manager ∧ B.token.addr ≠ Posm.addr)
    (accOut : ∀ a ∈ B.readAccounts, a ≠ manager ∧ a ≠ Posm.addr)
    {r m : Frame.Running} (P : Frame.Run.Prefix r m) {start : World} (ours : Lp.Ours r.context)
    (prot : ProtOn B.readAccounts r.state.world) (toStart : RulesOver B start [] r.state.world)
    (own : ∀ c ∈ callsAmong (ownCalls (did P)), OwnCallOK B c ∧
      TransferTakesAtMost B c.call c.inside c.after ∧ BalanceAnsweredTruly B c.call) :
    RulesOver B start (did P) m.state.world := by
  have first : MoveOK B ⟨start, r.state.world, none⟩ := by
    have moves := toStart.moveOK
    rw [movesOver_eq, movesFrom_nil] at moves
    exact moves _ (List.mem_cons_self ..)
  obtain ⟨moves, ending, -⟩ := movesOK_did B tokOut accOut P start ours prot first
    (fun c member => (own c member).1)
  refine RulesOver.of_moves (fun mv member => ?_) (callRules_of_ownCalls B (did P)
    (fun c member => ⟨fun outside => ((own c member).1.2 outside).1, (own c member).2⟩))
  rw [movesOver_eq] at member
  rcases List.mem_append.mp member with member | member
  · exact moves mv member
  · rcases List.mem_cons.mp member with rfl | member
    · exact ending
    · cases member

end Blanc.V4.Headline

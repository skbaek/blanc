import Blanc.Chain.NoFault
import Blanc.Uniswap.V4.Proof.IntegritySpanLock
import Blanc.Uniswap.V4.Proof.WithdrawalCallHeadline

/-!
# Uniswap v4: a withdrawal made by a call (`v4_withdraws_in_call`)

The call statement `v4_withdraws_in_call_headline` (`Headline/WithdrawalCall.lean`) at the gas
figure `Lp.walkFigure`. A position with no subscriber is `withdrawnIn_call_unsubscribed`
(`Proof/WithdrawalCallHeadline.lean`). For a position with a subscriber the request is the bundle
`multicall([unsubscribe(t), removal])`, and `withdrawnIn_call_subscribed` runs it in the frame the
call ran (`withdrawalCall_frame`) by the same composed theorem as the transaction statement,
`Lp.bundle_withdrawn`, with the call's own pieces:

* the join's premises where the removal leg starts (`Lp.legJoinPremises_of`): the position there
  as where the call starts (`Lp.firstLeg_parts_of`, the subscriber's conduct inside the call
  `outsideCall_samePosition_inCall`, and the lock word across its outside calls
  `outsideCall_noRequest_inCall`); the books there (`Lp.joinBooks_of_reached`), the leg's place
  reached from the transaction's own frame outside the manager's code through the call's frame
  (`ReachedOutside.trans`), with the token's rules to it (`RulesOver.append_step`: to where the
  call starts, then along the first leg);
* the gas: the walks' figure for a subscribed position is the uniform figure
  (`Lp.uniformFigure_le_walkFigure_of_subscribed`), which covers the bundle's floor;
* a subscriber's notification returns at every address (`spawnedChildReturns`).
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4 Blanc.V4 Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PositionManager.GasMulticall (bundleResults)

/-! ### Generic facts -/

/-- **Places reached outside an account's code compose**: a place reached from a node reached from
`F` is reached from `F`, with what stood before the two one after the other. -/
theorem _root_.Blanc.Chain.ReachedOutside.trans {a : Address} {F G n : Frame.Run.Node}
    {b1 b2 : List Item} (first : ReachedOutside a F b1 G) (second : ReachedOutside a G b2 n) :
    ReachedOutside a F (b1 ++ b2) n := by
  induction first with
  | here _ => exact second
  | next other resumes _ ih =>
    rw [List.append_assoc]
    exact .next other resumes (ih second)
  | enter other enters _ ih =>
    rw [List.cons_append]
    exact .enter other enters (ih second)

/-- The changes of world along two lists one after the other: those along the first, then those
along the second from where the first left off. -/
theorem movesFrom_append (tok : Address) (use : Option Call) :
    ∀ (w : World) (A B : List Item), movesFrom tok use w (A ++ B) =
      ((movesFrom tok use w A).1 ++ (movesFrom tok use (movesFrom tok use w A).2 B).1,
        (movesFrom tok use (movesFrom tok use w A).2 B).2)
  | w, [], B => by
    simp only [List.nil_append, movesFrom_nil]
  | w, .step b :: A, B => by
    simp only [List.cons_append, movesFrom_step, movesFrom_append tok use _ A B]
  | w, .call made inside after :: A, B => by
    simp only [List.cons_append, movesFrom_call, movesFrom_append tok use after A B,
      List.append_assoc]

/-- Over nothing done, from a world to itself, a token keeps the rules. -/
theorem RulesOver.nil_self (B : RuleBook) (w : World) : RulesOver B w [] w := by
  refine RulesOver.of_moves (fun m member => ?_) (fun _ _ _ member => ?_)
  · rw [movesOver_eq, movesFrom_nil, List.nil_append, List.mem_singleton] at member
    subst member
    exact MoveOK.of_same rfl rfl
  · rw [everywhere] at member
    cases member

/-- **The rules over two stretches one after the other**, the second starting with an instruction
run in the world the first ends in. -/
theorem RulesOver.append_step {B : RuleBook} {w0 w1 w2 : World} {A rest : List Item}
    {b : Frame.Running} (first : RulesOver B w0 A w1) (second : RulesOver B w1 (.step b :: rest) w2)
    (at1 : b.state.world = w1) : RulesOver B w0 (A ++ .step b :: rest) w2 := by
  have m1 := first.moveOK
  have m2 := second.moveOK
  rw [movesOver_eq] at m1
  rw [movesOver_eq, movesFrom_step] at m2
  refine RulesOver.of_moves (fun m member => ?_) (fun made inside after member => ?_)
  · rw [movesOver_eq, movesFrom_append, movesFrom_step] at member
    rcases List.mem_append.mp member with member | last
    · rcases List.mem_append.mp member with inA | inB
      · exact m1 m (List.mem_append_left _ inA)
      · rcases List.mem_cons.mp inB with rfl | inR
        · rw [at1]
          exact m1 _ (List.mem_append_right _ List.mem_cons_self)
        · exact m2 m (List.mem_append_left _ (List.mem_cons_of_mem _ inR))
    · exact m2 m (List.mem_append_right _ last)
  · rcases mem_everywhere_append.mp member with h | h
    · exact ⟨first.transferMost _ _ _ h, first.balanceTrue _ _ _ h⟩
    · exact ⟨second.transferMost _ _ _ h, second.balanceTrue _ _ _ h⟩

/-- What a prefix ending elsewhere did starts with its first instruction. -/
theorem did_prefix_head {r m : Frame.Running} (P : Frame.Run.Prefix r m) (ne : r ≠ m) :
    ∃ rest, did P = .step r :: rest := by
  cases P with
  | stop => exact absurd rfl ne
  | next hs tail => exact ⟨_, by rw [did]⟩
  | callDone hs hen hres tail => exact ⟨_, by rw [did]⟩
  | callRan hs hen child hres tail => exact ⟨_, by rw [did]⟩

/-! ### The lock word inside the call -/

/-- **An outside call of a withdrawal call's attempt made with no request under way returns with
none**: the lock carry (`lockCarry`) from the frame the call ran, whose run tried what the call
tried, over the call's hash list. -/
theorem outsideCall_noRequest_inCall {hist : History} {freshAt posmFreshAt : Nat}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {c : CallTried}
    (readFor : ReadForCall hist freshAt posmFreshAt)
    (triedIn : TriedInNext landing tx admitted execution c) {G : Frame.Run.Node}
    (facts : FrameEntryFacts G) (stored : G.start.state.world.state.getCode Posm.addr = Posm.code)
    (ours : Lp.Ours G.start.context) (rootOurs : Lp.Ours c.made.call.message.context)
    (inside : c.made.inside = tried G.run) :
    ∀ c' ∈ callsAmong (ownCalls [c.made.attempt]), ¬ Lp.Ours c'.call.message.context →
      Lp.NoRequest c'.call.start → Lp.NoRequest c'.after := by
  obtain ⟨forks, placed⟩ := readFor
  have runsSpan := posmCodeRunsIn_callHashed posmDelegatesToSelf forks placed triedIn
  have frm : LockFrm (callHashed landing c) G := by
    refine ⟨facts, stored, ours, fun x member => ?_⟩
    rw [← inside] at member
    unfold callHashed
    refine mem_everywhere_append.mpr (.inr ?_)
    rw [CallMade.attempt, everywhere, everywhere, List.append_nil]
    exact List.mem_cons_of_mem _ member
  have carried := lockCarry posmFrameRules runsSpan _ frm
  intro c' member out none
  refine Lp.noRequest_of_locker ?_ none
  rw [CallMade.attempt, ownCalls_call] at member
  rcases List.mem_cons.mp member with rfl | member
  · exact absurd rootOurs out
  rcases List.mem_append.mp member with member | member
  · rw [ite_eq_left rootOurs, inside] at member
    exact carried c' member out
  · rw [ownCalls] at member
    cases member

/-! ### The subscribed case -/

/-- **A withdrawal made by a call, for a position with a subscriber**: the call statement's
conclusion from its premises at the gas figure `Lp.walkFigure`, by `Lp.bundle_withdrawn` in the
frame the call ran. -/
theorem withdrawnIn_call_subscribed {hist : History} {freshAt posmFreshAt : Nat}
    {held : Holding} {ask : Ask} {depth : Nat} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {c : CallTried} {books : RuleBooks}
    (readFor : ReadForCall hist freshAt posmFreshAt)
    (triedIn : TriedInNext landing tx admitted execution c)
    (asks : Asks Lp.walkFigure held ask depth c.made.call)
    (ready : ReadyAt c held (sentBy c.made.call))
    (kept : KeptAsReadInside hist c.made.call.start held.t (callHashed landing c) c.made.attempt)
    (behave : CurrenciesBehave books hist freshAt landing c held ask depth
      (PlainAt c.made.call.start.state ask.recipient))
    (minimaMet : MinimaMet held ask c.made.attempt)
    (certain : CertainInside hist landing held c)
    (subscribed : held.subscribed = true) :
    WithdrawnIn books held ask c.made.call.result c.made.kept ∧
      Lp.WithdrawalReply c.made.call.result bundleResults := by
  have outsideKept := outsideCall_samePosition_inCall readFor triedIn asks ready kept certain
  obtain ⟨f, s, G, startG, message, startW, -, result, insideG, gasG,
    ⟨triedG, warm, heldG, blockG, codesG⟩, reached⟩ := withdrawalCall_frame readFor triedIn asks ready
  have rootOurs : Lp.Ours c.made.call.message.context := .inr asks.2.1
  have ctxOurs : Lp.Ours f.message.context := by
    rw [← message]
    exact rootOurs
  have subscriberLock := outsideCall_noRequest_inCall readFor triedIn triedG.facts heldG.stored
    (by rw [startG]; exact ctxOurs) rootOurs insideG
  obtain ⟨forks, placed⟩ := readFor
  obtain ⟨admits, isRun, -⟩ := triedIn
  obtain ⟨⟨⟨target, recip⟩, -, -, hstatic, kindCall⟩, ⟨-, codePosm⟩, calldata, ⟨live, hdl⟩, gasAsk,
    depthAsk, ⟨hpartHeld, holdsHeld, recipFits, covered⟩⟩ := asks
  obtain ⟨⟨ownerNZ, ownerEq, poolEq, liqEq, -⟩, subSet, callerOwner, hlocked, noReq, -⟩ := ready
  obtain ⟨-, slotsApart, -⟩ := certain
  have fresh : FreshAtBlockEnd hist freshAt := placed.1
  -- Read everything at the frame: its context `f.message.context` and its world `s.world`.
  unfold sentBy at callerOwner
  unfold SubscriberSetAt at subSet
  rw [message] at target recip hstatic kindCall codePosm calldata live gasAsk depthAsk callerOwner
  rw [startW] at ownerEq poolEq liqEq hlocked noReq gasAsk slotsApart subSet
  rcases G with ⟨st, ex, grun⟩
  dsimp only at startG insideG result
  subst startG
  have facts := triedG.facts
  have entered : (⟨0, f.message.context, s⟩ : Frame.Running).Entered := facts.entered
  have hfork : f.message.context.block.fork ∈ managerForks := by
    have b : f.message.context.block = landing.block := blockG
    rw [b]
    exact landing.fork_mem
  have hmgr : s.world.state.getCode manager = managerCode := facts.stored
  have hposm : s.world.state.getCode Posm.addr = Posm.code := heldG.stored
  have hwarm : Posm.addr ∈ s.accessedAddresses := by
    have w := warm.1
    change f.message.context.recipient ∈ s.accessedAddresses at w
    rw [recip] at w
    exact w
  change Lp.liquidity s.world held.t = held.liquidity at liqEq
  have holds : 0 < Lp.liquidity s.world held.t := by rw [liqEq]; exact holdsHeld
  have subNZ : Lp.subscriber s.world held.t ≠ 0 := subSet subscribed
  have writer : ask.recipient ≠ manager := recipFits.1.1
  -- Codes at the frame: those the history ends with, through the transaction's entry.
  have codeAt : ∀ {b : Address}, (hist.now.state.getCode b).size ≠ 0 →
      ¬ isValidDelegation (hist.now.state.getCode b) →
      (s.world.state.getCode b).size ≠ 0 ∧ getDelegatedCodeAddress (s.world.state.getCode b) = none := by
    intro b size nd
    have atRoot := Lp.call_code_of_now isRun size nd rfl
    have atS : s.world.state.getCode b = hist.now.state.getCode b :=
      (codesG b (by rw [atRoot]; exact size)).trans atRoot
    rw [atS]
    refine ⟨size, ?_⟩
    unfold getDelegatedCodeAddress
    rw [ite_eq_right nd]
  -- Currency 1 is the book's token.
  have tokenSide := behave .token1
  have token : held.pool.currency1 = books.forCurrency1.token.addr := by
    by_cases ether : held.pool.currency1 = 0
    · simp only [currencyOf, ether, ↓reduceIte] at tokenSide
      have fits : EtherFits hist freshAt landing := tokenSide.1
      have ordered := Lp.ordered_of_call (W := s.world) (G := ⟨_, ex, grun⟩) forks fresh admits isRun
        poolEq fits slotsApart reached rfl holds
      rw [ether] at ordered
      exact absurd ordered (Nat.not_lt_zero _)
    · simp only [currencyOf, ether, ↓reduceIte, RuleBooks.forSide] at tokenSide
      exact tokenSide.1.symm
  have nonzero : currencyOf held.pool .token1 ≠ 0 := by
    change held.pool.currency1 ≠ 0
    rw [token]
    exact books.forCurrency1.token.addr_ne_zero
  simp only [nonzero, ↓reduceIte, RuleBooks.forSide] at tokenSide
  obtain ⟨-, reads1, toCall1, inside1, -, -⟩ := tokenSide
  -- The recipient's ether.
  have notHead : c.made.call.message.target ≠ some ask.recipient := by
    rw [message, target]
    intro same
    exact recipFits.1.2.1 (Option.some.inj same).symm
  have etherPays := etherPays_of_behave_call (G := ⟨_, ex, grun⟩) behave insideG startW hfork writer
    notHead
  -- The gas: the walks' figure for a subscribed position covers the bundle's floor.
  have bundled : Lp.withdrawGasFloorBundled (ask.gas.forSide .token0) (ask.gas.forSide .token1) ≤
      s.machine.gasLeft := by
    rw [gasG]
    exact Lp.uniformFigure_covers_bundled
      ((Lp.uniformFigure_le_walkFigure_of_subscribed _ _ _ _ subscribed).trans gasAsk) subscribed
  -- The token's rules to where the leg starts: to where the call starts, then along the first leg.
  have legRules : ∀ {st2 : Frame.State} (P : Frame.Run.Prefix ⟨0, f.message.context, s⟩
      ⟨0x1be1, f.message.context, st2⟩) {v : PositionManager.GasUnsubscribe.Vals},
      Lp.FirstLeg f.message.context s v st2 P → ∀ B : RuleBook, BookReadsApart B hist →
      KeepsRulesToCall B hist freshAt landing c → KeepsRulesInside B c.made.attempt →
      RulesOver B landing.world (c.before ++ did P) st2.world := by
    intro st2 P v leg B reads toCall inside
    have tokOut : B.token.addr ≠ manager ∧ B.token.addr ≠ Posm.addr :=
      ⟨(reads _ List.mem_cons_self).1, (reads _ List.mem_cons_self).2.1⟩
    have accOut : ∀ a ∈ B.readAccounts, a ≠ manager ∧ a ≠ Posm.addr := fun a m =>
      ⟨(reads a (List.mem_cons_of_mem _ m)).1, (reads a (List.mem_cons_of_mem _ m)).2.1⟩
    have coded : ∀ a ∈ B.readAccounts, (s.world.state.getCode a).size ≠ 0 := fun a m =>
      (codeAt (reads a (List.mem_cons_of_mem _ m)).2.2.1 (reads a (List.mem_cons_of_mem _ m)).2.2.2).1
    have alongP := Lp.firstLeg_rulesOver_of B tokOut accOut leg ctxOurs hfork coded
      (RulesOver.nil_self B s.world) fun c' member cOurs => by
        obtain ⟨c'', mem', hcall, hafter, hin⟩ := Lp.ownCalls_did_prefix grun insideG P rootOurs c' member
        have rules := inside c'' (by rw [contractCalls_eq]; exact mem') (by rw [hcall]; exact cOurs)
        rw [hcall, hafter, hin cOurs] at rules
        exact rules
    obtain ⟨rest, head⟩ := did_prefix_head P
      (fun h => Frame.Running.noConfusion h (fun pc _ _ => absurd pc (by decide)))
    rw [head] at alongP ⊢
    have toS : RulesOver B landing.world c.before s.world := by
      rw [← startW]
      exact toCall.2.2
    exact RulesOver.append_step toS alongP rfl
  -- The join's premises where the leg starts.
  have prem : ∀ (st2 : Frame.State)
      (P : Frame.Run.Prefix ⟨0, f.message.context, s⟩ ⟨0x1be1, f.message.context, st2⟩),
      Lp.FirstLeg f.message.context s (Lp.unsubscribeVals s.world f.message.context held.t) st2 P →
      Lp.LegJoinPremises books held ask s.world st2.world (Lp.callSeeds landing c st2.world held.t) ∧
        (held.pool.currency0 = 0 → EtherState (Lp.callSeeds landing c st2.world held.t) 0 st2.world 0) ∧
        Lp.position st2.world held.t = Lp.position s.world held.t ∧
        Lp.liquidity st2.world held.t = Lp.liquidity s.world held.t := by
    intro st2 P leg
    -- The leg's place, reached through the call's frame.
    have hm : Frame.run ⟨0x1be1, f.message.context, st2⟩ = ex :=
      (Frame.Run.run_eq_of_prefix P).symm.trans ((Frame.run_iff _ _).mp ⟨grun⟩)
    obtain ⟨u⟩ : Nonempty (Frame.Run ⟨0x1be1, f.message.context, st2⟩ (.exit ex)) :=
      (Frame.run_iff _ _).mpr hm
    have split : grun = Frame.Run.append P u := Subsingleton.elim _ _
    have reachedLeg := reachedOutside_append (a := manager)
      (show f.message.context.recipient ≠ manager by rw [recip]; decide +kernel) P u
    rw [← split] at reachedLeg
    have reached2 := reached.trans reachedLeg
    -- The position where the leg starts.
    obtain ⟨positionKept, ownerKept, liquidityKept, unsub1, noReq1⟩ :=
      Lp.firstLeg_parts_of (root := c.made) grun rfl insideG rootOurs slotsApart.2 rfl leg rfl
        outsideKept subscriberLock
    have pool1 : Lp.poolKey st2.world held.t = held.pool := by
      change (Lp.position st2.world held.t).key = _
      rw [positionKept]
      exact poolEq
    -- The steps that stood before the leg's place are in the call's hash list.
    have beforeIn : ∀ b, Item.step b ∈ everywhere (c.before ++ did P) →
        Item.step b ∈ everywhere (callHashed landing c) := by
      intro b seen
      unfold callHashed
      rcases mem_everywhere_append.mp seen with inBefore | inP
      · exact mem_everywhere_append.mpr (.inl (mem_everywhere_append.mpr (.inr inBefore)))
      · refine mem_everywhere_append.mpr (.inr ?_)
        rw [← keeping_never_tried P (fun out h => by cases h)] at inP
        have kept' := step_mem_everywhere_keeping Lp.Ours (tried P) inP
        change Item.step b ∈ everywhere [Item.call c.made.call (keeping Lp.Ours c.made.inside)
          c.made.after]
        rw [insideG, split, CallView.tried_append, keeping_append, everywhere]
        exact List.mem_cons_of_mem _ (List.mem_append_left _
          (CallView.mem_everywhere_append.mpr (Or.inl kept')))
    obtain ⟨rel, listed, lockFacts, preApart, locked, etherW, ordered, owedFits, tokenAt⟩ :=
      Lp.joinBooks_of_reached (G := ⟨⟨0x1be1, f.message.context, st2⟩, ex, u⟩) forks fresh admits
        isRun pool1 token behave (ManagerSlotsApart.of_position slotsApart.1 positionKept.symm)
        reached2 beforeIn rfl (legRules P leg _ reads1 toCall1 inside1) fun token0 => by
          have side := behave .token0
          simp only [currencyOf, token0, ↓reduceIte, RuleBooks.forSide] at side
          exact legRules P leg _ side.2.1 side.2.2.1 side.2.2.2.1
    have codeAt1 : ∀ {b : Address}, (hist.now.state.getCode b).size ≠ 0 →
        ¬ isValidDelegation (hist.now.state.getCode b) →
        (st2.world.state.getCode b).size ≠ 0 ∧
          getDelegatedCodeAddress (st2.world.state.getCode b) = none := by
      intro b size nd
      obtain ⟨sizeS, plainS⟩ := codeAt size nd
      rw [(code_tried_calls sizeS P rfl (fun _ h => by cases h)).1 _ rfl]
      exact ⟨sizeS, plainS⟩
    refine ⟨Lp.legJoinPremises_of behave token
      ((code_tried_calls managerCode_size_ne P hmgr (fun _ h => by cases h)).1 _ rfl)
      ((code_tried_calls Posm.code_size_ne P hposm (fun _ h => by cases h)).1 _ rfl)
      (by rw [pool1]; exact covered.1) (ownerKept.trans ownerEq) ownerNZ
      (by rw [liquidityKept, liqEq]; exact hpartHeld) (by rw [liquidityKept]; exact holds) unsub1 noReq1
      (fun x member => List.mem_append_right _ member) pool1 rel listed lockFacts preApart locked
      ordered owedFits tokenAt codeAt1, etherW, positionKept, liquidityKept⟩
  -- The bundle, in the call's frame.
  obtain ⟨out, outcome, done⟩ := Lp.bundle_withdrawn (c := c) grun rfl insideG (by rw [message])
    facts behave etherPays recipFits minimaMet outsideKept (fun w => Lp.callSeeds landing c w held.t)
    (fun w => Lp.callSeeds_hashed landing c w held.t) prem subscribed ⟨recip, codePosm⟩ hfork calldata
    hstatic depthAsk hmgr hposm noReq hlocked callerOwner ownerNZ ownerEq poolEq subNZ live hdl
    entered bundled hwarm fun a => spawnedChildReturns a
  obtain ⟨meter, sub, trail, settles⟩ :=
    settle_finished_call (f := f) (output := bundleResults) (out := out) kindCall
  have returned : c.made.call.result =
      .ok (.success bundleResults out.machine.gasLeft meter out.world sub trail) := by
    rw [result, outcome]
    exact settles
  have coded := (spine_keep_code grun Posm.code_size_ne hposm).2 _ outcome
  exact ⟨(done _ ⟨out.machine.gasLeft, meter, sub, trail, returned⟩).1, _, _, _, _, _, returned, coded⟩

/-! ### The statement -/

/-- **Uniswap v4: a withdrawal call succeeds**, at the gas figure `Lp.walkFigure`: for a position
with no subscriber `withdrawnIn_call_unsubscribed`, with one `withdrawnIn_call_subscribed`. -/
theorem v4_withdraws_in_call : v4_withdraws_in_call_headline Lp.walkFigure := by
  intro hist freshAt posmFreshAt held ask depth landing tx admitted execution c readFor triedIn asks
    ready books kept behave minimaMet certain
  cases subscribed : held.subscribed
  · exact (withdrawnIn_call_unsubscribed readFor triedIn asks ready kept behave minimaMet certain
      subscribed).1
  · exact (withdrawnIn_call_subscribed readFor triedIn asks ready kept behave minimaMet certain
      subscribed).1

end Blanc.V4.Headline

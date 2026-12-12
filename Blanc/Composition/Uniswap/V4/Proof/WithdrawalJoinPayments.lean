import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinSites
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalReachedChild
import Blanc.Chain.FrameInProgress
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinBooks
import Blanc.Composition.Uniswap.V4.Proof.IntegrityManagerSpan
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinHeadlinePremises
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinTx
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalRemovalSolvency

/-!
# What the actual removal site owes the two takes, from the execution

`v4_withdrawn_of_sends` took, at each actual removal site of the withdrawal's callback, what the
site owes the two takes (`Lp.RemovalPaymentSite`). This module produces it from the execution.

* The callback the request's frame actually spawns (`Lp.ActualCallback`) runs inside what the
  transaction's call tried, and enters with the facts every frame of the call tree has
  (`Lp.ActualCallback.scope`).
* A frame spawned along a frame in that scope is tracked by the seeds: what the manager hashed in
  a successful run of it is among what it hashed in what the call tried
  (`Lp.spawn_tracked`), through the calls the two contracts made
  (`mem_everywhere_keeping_of_ownCalls`).
* At the site, the removal's receipt names one world (`Lp.receipt_world_unique`); there the two
  TAKE_PAIR credits read what the position is owed, their keys are not the count's, the lock flag
  is still raised (`Lp.NegativeModifyCore.unlockKept`) and every nonempty code is kept
  (`Lp.receipt_code`), for a positive amount (`Lp.negativeSiteFacts`) and for `0`
  (`Lp.zeroSiteFacts`). With the currencies' code and, for ether, the ether invariant at the
  callback's world (`Lp.etherState_of_landing`, `EtherState.callbackWorld`), these are the two
  take stages (`Lp.removalPaymentSite_of_books`), and from the transaction they are
  `v4_withdrawn_of_sends`'s `payments` (`Lp.removalPaymentSite_of_execution`).
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift

/-- What code did inside a call listed in everything that happened is listed there too. -/
theorem mem_everywhere_nested {made : Call} {inside : List Item} {after : World} {item : Item}
    (seen : item ∈ everywhere inside) :
    ∀ items, Item.call made inside after ∈ everywhere items → item ∈ everywhere items
  | [], h => by rw [everywhere] at h; cases h
  | .step _ :: rest, h => by
    rw [everywhere] at h ⊢
    rcases List.mem_cons.mp h with h | h
    · cases h
    · exact List.mem_cons_of_mem _ (mem_everywhere_nested seen rest h)
  | .call _ i _ :: rest, h => by
    rw [everywhere] at h ⊢
    rcases List.mem_cons.mp h with h | h
    · cases h
      exact List.mem_cons_of_mem _ (List.mem_append_left _ seen)
    · refine List.mem_cons_of_mem _ ?_
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (mem_everywhere_nested seen i h)
      · exact List.mem_append_right _ (mem_everywhere_nested seen rest h)
termination_by items => sizeOf items

/-- A step of what was kept with no callee followed is a step of what was kept following any
callees. -/
theorem step_mem_everywhere_keeping (followed : CallContext → Prop) {b : Frame.Running} :
    ∀ items, Item.step b ∈ everywhere (keeping (fun _ => False) items) →
      Item.step b ∈ everywhere (keeping followed items)
  | [], h => by rw [keeping, everywhere] at h; cases h
  | .step _ :: rest, h => by
    rw [keeping, everywhere] at h
    rw [keeping, everywhere]
    rcases List.mem_cons.mp h with h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (step_mem_everywhere_keeping followed rest h)
  | .call c i _ :: rest, h => by
    classical
    rw [keeping, everywhere] at h
    rw [keeping, everywhere]
    rcases List.mem_cons.mp h with h | h
    · cases h
    refine List.mem_cons_of_mem _ ?_
    rcases List.mem_append.mp h with h | h
    · refine List.mem_append_left _ ?_
      rw [ite_eq_right not_false] at h
      by_cases ok : succeeded c.result = true
      · rw [ite_eq_left ok] at h
        by_cases f : followed c.message.context
        · rw [ite_eq_left f]
          exact step_mem_everywhere_keeping followed i h
        · rw [ite_eq_right f, ite_eq_left ok]
          exact h
      · rw [ite_eq_right ok, everywhere] at h
        cases h
    · exact List.mem_append_right _ (step_mem_everywhere_keeping followed rest h)
termination_by items => sizeOf items

open Classical in
/-- **A call the two contracts made is listed, as kept, in what was kept following them**: with
what its code tried kept the same way when it runs one of the two contracts, and otherwise what it
did when it succeeded, nothing when it failed. -/
theorem mem_everywhere_keeping_of_ownCalls :
    ∀ items {made : Call} {inside : List Item} {after : World},
      Item.call made inside after ∈ ownCalls items →
      Item.call made (if Lp.Ours made.message.context then keeping Lp.Ours inside
        else if succeeded made.result then keeping (fun _ => False) inside else []) after ∈
        everywhere (keeping Lp.Ours items)
  | [], _, _, _, h => by rw [ownCalls] at h; cases h
  | .step _ :: rest, _, _, _, h => by
    rw [ownCalls] at h
    rw [keeping, everywhere]
    exact List.mem_cons_of_mem _ (mem_everywhere_keeping_of_ownCalls rest h)
  | .call c body w :: rest, _, _, _, h => by
    rw [ownCalls] at h
    rw [keeping, everywhere]
    rcases List.mem_cons.mp h with h | h
    · cases h
      exact List.mem_cons_self
    refine List.mem_cons_of_mem _ ?_
    rcases List.mem_append.mp h with h | h
    · by_cases ours : Lp.Ours c.message.context
      · rw [ite_eq_left ours] at h
        rw [ite_eq_left ours]
        exact List.mem_append_left _ (mem_everywhere_keeping_of_ownCalls body h)
      · rw [ite_eq_right ours] at h
        cases h
    · exact List.mem_append_right _ (mem_everywhere_keeping_of_ownCalls rest h)
termination_by items => sizeOf items

end Blanc.V4.Headline

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Headline

/-- A place a prefix of a run reaches is on the run's spine, with the rest of the run. -/
theorem Lp.node_of_prefix {start site : Frame.Running} {e : Except Fault Frame.Exit}
    (run : Frame.Run start (.exit e)) (path : Frame.Run.Prefix start site) :
    ∃ tail : Frame.Run site (.exit e), (⟨site, e, tail⟩ : Frame.Run.Node) ∈ Frame.Run.spine run := by
  have hsite := (Frame.Run.run_eq_of_prefix path).symm.trans ((Frame.run_iff start e).mp ⟨run⟩)
  obtain ⟨tail⟩ : Nonempty (Frame.Run site (.exit e)) := (Frame.run_iff site e).mpr hsite
  exact ⟨tail, (Frame.Run.Node.prefix_iff_mem_spine ⟨start, e, run⟩ ⟨site, e, tail⟩).mp
    ⟨path, rfl, Subsingleton.elim _ _⟩⟩

/-- **A frame spawned along a frame of the call tree enters with the entry facts**: at a place a
prefix of a run with the entry facts reaches, the frame it spawns and enters, run any way. -/
theorem Lp.spawn_facts {start site cr : Frame.Running} {e out : Except Fault Frame.Exit}
    {run : Frame.Run start (.exit e)} (facts : FrameEntryFacts ⟨start, e, run⟩)
    (path : Frame.Run.Prefix start site) {child : Frame} {p : Pending} {pc : Nat}
    (spawn : step site = .ok (.spawn child p pc)) (entered : enter child = .run cr)
    (childRun : Frame.Run cr (.exit out)) : FrameEntryFacts ⟨cr, out, childRun⟩ := by
  obtain ⟨_, inSpine⟩ := Lp.node_of_prefix run path
  exact facts.childAt inSpine childRun spawn entered

/-- **A frame of the two contracts spawned along a frame in the call's scope is in its scope**:
it has a run whose calls of the two contracts are among those of `root`, and it enters with the
entry facts. -/
theorem Lp.spawn_scope {root : CallMade} {start site cr : Frame.Running}
    {e : Except Fault Frame.Exit} {run : Frame.Run start (.exit e)}
    (facts : FrameEntryFacts ⟨start, e, run⟩)
    (scope : ∀ i ∈ ownCalls (tried run), i ∈ ownCalls root.inside)
    (path : Frame.Run.Prefix start site) {child : Frame} {p : Pending} {pc : Nat}
    (spawn : step site = .ok (.spawn child p pc)) (entered : enter child = .run cr)
    (ours : Lp.Ours child.message.context) :
    ∃ out, ∃ childRun : Frame.Run cr (.exit out), FrameEntryFacts ⟨cr, out, childRun⟩ ∧
      ∀ i ∈ ownCalls (tried childRun), i ∈ ownCalls root.inside := by
  obtain ⟨out, childRun, inside⟩ := withdrawal_reached_child_run run path spawn entered ours
  exact ⟨out, childRun, Lp.spawn_facts facts path spawn entered childRun,
    fun i seen => scope i (inside i seen)⟩

/-- **The actual callback is in the call's scope**: a request frame starting at `start`, run with
the entry facts inside `root`'s scope, has its actual callback (a frame of the position manager)
run inside that scope, entered with the entry facts. -/
theorem Lp.ActualCallback.scope {root : CallMade} {start : Frame.Running} {callback : Frame}
    {state : Frame.State} {e : Except Fault Frame.Exit} {run : Frame.Run start (.exit e)}
    (facts : FrameEntryFacts ⟨start, e, run⟩)
    (scope : ∀ i ∈ ownCalls (tried run), i ∈ ownCalls root.inside)
    (actual : Lp.ActualCallback start callback state) (ours : Lp.Ours callback.message.context) :
    ∃ out, ∃ cbRun : Frame.Run ⟨0, callback.message.context, state⟩ (.exit out),
      FrameEntryFacts ⟨_, out, cbRun⟩ ∧ ∀ i ∈ ownCalls (tried cbRun), i ∈ ownCalls root.inside := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨path⟩, spawn, unlockOurs, unlockEntered, ⟨path'⟩, spawn',
    callbackEntered⟩ := actual
  obtain ⟨_, unlockRun, unlockFacts, unlockScope⟩ :=
    Lp.spawn_scope facts scope path spawn unlockEntered unlockOurs
  exact Lp.spawn_scope unlockFacts unlockScope path' spawn' callbackEntered ours

/-- **A frame spawned along a frame in the call's scope is tracked by the seeds**: each successful
run of it enters with the entry facts, and what the manager hashed in it is among the seeds, when
the seeds list what the manager hashed in what `root` tried. -/
theorem Lp.spawn_tracked {root : CallMade} {seeds : List Bytes} {start site : Frame.Running}
    {e : Except Fault Frame.Exit} {run : Frame.Run start (.exit e)}
    (facts : FrameEntryFacts ⟨start, e, run⟩)
    (scope : ∀ i ∈ ownCalls (tried run), i ∈ ownCalls root.inside)
    (hashed : ∀ pre ∈ hashedBy manager [root.attempt], pre ∈ seeds)
    (path : Frame.Run.Prefix start site) {child : Frame} {p : Pending} {pc : Nat}
    (spawn : step site = .ok (.spawn child p pc)) :
    ∀ (running : Frame.Running) (raw : Frame.Exit) (t : Frame.Run running (.exit (.ok raw))),
      enter child = .run running →
      (∃ output gas meter w sub trail, settle child raw = .ok (.success output gas meter w sub trail)) →
        FrameEntryFacts ⟨running, .ok raw, t⟩ ∧ HashedAmong seeds (did t) := by
  classical
  intro running raw t entered ⟨output, gas, meter, w, sub, trail, settled⟩
  refine ⟨Lp.spawn_facts facts path spawn entered t, ?_⟩
  obtain ⟨made, inside, after, _, _, item, seen, _⟩ := payment_at_reached_site run path spawn
  rcases item with ⟨_, done, _⟩ | ⟨_, cr, raw', c, begins, _, result, contents⟩
  · rw [entered] at done
    cases done
  cases begins.symm.trans entered
  have exits : Except.ok raw = raw' := by
    rw [← (Frame.run_iff running _).mp ⟨t⟩, ← (Frame.run_iff running _).mp ⟨c⟩]
  subst exits
  cases Subsingleton.elim t c
  have ok : succeeded made.result = true := by rw [result]; change succeeded (settle child raw) = true; rw [settled]; rfl
  have finished : Frame.rawFinished (.ok raw) = true :=
    Frame.finished_of_settlementCommits (frame := child) (by
      unfold Frame.settlementCommits
      change (match settle child raw with | .ok (.success ..) => true | _ => false) = true
      rw [settled])
  have kept := mem_everywhere_keeping_of_ownCalls root.inside (scope _ seen)
  intro item member pre hashedIt
  cases item with
  | call => cases hashedIt
  | step b =>
    have inKeep : Item.step b ∈ everywhere (keeping (fun _ => False) (tried t)) := by
      rw [keeping_never_tried t (fun out exited => by cases exited; exact finished)]
      exact member
    have inside' : Item.step b ∈ everywhere (if Lp.Ours made.message.context then keeping Lp.Ours inside
        else if succeeded made.result then keeping (fun _ => False) inside else []) := by
      rw [contents]
      by_cases ours : Lp.Ours made.message.context
      · rw [ite_eq_left ours]
        exact step_mem_everywhere_keeping Lp.Ours _ inKeep
      · rw [ite_eq_right ours, ite_eq_left ok]
        exact inKeep
    have inAttempt : Item.step b ∈ everywhere [root.attempt] := by
      unfold CallMade.attempt
      rw [everywhere, everywhere, List.append_nil]
      exact List.mem_cons_of_mem _ (mem_everywhere_nested inside' _ kept)
    exact hashed pre (List.mem_filterMap.mpr ⟨_, inAttempt, hashedIt⟩)

/-- **A take spawned along a frame in the call's scope**: the transfer it makes, at the site its
walk reaches, is tracked by the seeds and is reached as a call recorded under `root`, made from
the take's context. -/
theorem Lp.take_reached {root : CallMade} {seeds : List Bytes} {cb cut : Frame.Running}
    {e : Except Fault Frame.Exit} {cbRun : Frame.Run cb (.exit e)}
    (facts : FrameEntryFacts ⟨cb, e, cbRun⟩)
    (scope : ∀ i ∈ ownCalls (tried cbRun), i ∈ ownCalls root.inside)
    (hashed : ∀ pre ∈ hashedBy manager [root.attempt], pre ∈ seeds)
    (takeAt : Frame.Run.Prefix cb cut) {take : Frame} {p : Pending} {pc : Nat}
    (spawn : step cut = .ok (.spawn take p pc))
    (rec : take.message.context.recipient = manager) (currency : U256) (posted : World) :
    Lp.TakeNested take currency posted (Lp.TransferTracked seeds) ∧
      Lp.TakeNested take currency posted (fun child =>
        ∃ c, c.call.caller = some take.message.context ∧ Lp.ReachedPayment root child c) := by
  have inScope : ∀ running, enter take = .run running →
      ∃ out, ∃ takeRun : Frame.Run running (.exit out), FrameEntryFacts ⟨running, out, takeRun⟩ ∧
        ∀ i ∈ ownCalls (tried takeRun), i ∈ ownCalls root.inside := by
    intro running entered
    have context := Frame.enter_run_context entered
    have takeFacts := Lp.spawn_facts facts takeAt spawn entered (Frame.Run.canonical running)
    have code : take.message.context.code = managerCode := by
      rw [← context]
      exact takeFacts.executes (by rw [context]; exact rec)
    exact Lp.spawn_scope facts scope takeAt spawn entered (.inl ⟨rec, code⟩)
  refine ⟨fun running nsite nested entered ⟨npath⟩ _ nspawn _ transfer => ?_,
    fun running nsite nested entered ⟨npath⟩ _ nspawn _ _ => ?_⟩
  · obtain ⟨_, takeRun, takeFacts, takeScope⟩ := inScope running entered
    obtain ⟨_, _, _, kind, _⟩ := transfer
    exact ⟨.inl kind, Lp.spawn_tracked takeFacts takeScope hashed npath nspawn⟩
  · obtain ⟨_, takeRun, takeFacts, _⟩ := inScope running entered
    have context := Frame.enter_run_context entered
    have code : take.message.context.code = managerCode := by
      rw [← context]
      exact takeFacts.executes (by rw [context]; exact rec)
    obtain ⟨c, caller, reached⟩ := reachedPayment_of_take cbRun scope takeAt spawn entered
      (.inl ⟨rec, code⟩) npath nspawn
    obtain ⟨_, inSpine⟩ := Lp.node_of_prefix takeRun npath
    have siteContext : nsite.context = take.message.context :=
      (spine_context takeRun _ inSpine).trans context
    exact ⟨c, by rw [caller, siteContext], reached⟩

/-- **The two take sites, as the withdrawal's trace reaches them**, at a site a prefix of the
actual callback's run reaches, in the call's scope. -/
theorem Lp.etherTokenReachedSites_of_scope {root : CallMade} {seeds : List Bytes}
    {cb site : Frame.Running} {e : Except Fault Frame.Exit} {cbRun : Frame.Run cb (.exit e)}
    (facts : FrameEntryFacts ⟨cb, e, cbRun⟩)
    (scope : ∀ i ∈ ownCalls (tried cbRun), i ∈ ownCalls root.inside)
    (hashed : ∀ pre ∈ hashedBy manager [root.attempt], pre ∈ seeds)
    (walk : Frame.Run.Prefix cb site) (p : Nat) (before : World) :
    Lp.EtherTokenReachedSites root site p before seeds := by
  have toManager : ∀ {cur selected amount : U256} {take : Frame},
      Blanc.Lift.UniswapV4.PositionManager.GasCallback.TakeOfPair cur selected amount take →
      take.message.context.recipient = manager := fun pair => pair.1.trans managerWord_toAddress
  refine ⟨?_, ?_⟩
  · intro _ _ _ _ cut take path _ spawn _ _ _ pair
    obtain ⟨path⟩ := path
    exact Lp.take_reached facts scope hashed (Frame.Run.append walk path) spawn (toManager pair) _ _
  · intro _ _ _ cut take path _ spawn _ _ pair _
    obtain ⟨path⟩ := path
    exact Lp.take_reached facts scope hashed (Frame.Run.append walk path) spawn (toManager pair) _ _

/-- The transaction's seeds list what the manager hashed in what its call tried. -/
theorem Lp.landingSeeds_hashed {hist : History} (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (w : World) (t : U256) :
    ∀ pre ∈ hashedBy manager [(ownCall execution).made.attempt], pre ∈ Lp.landingSeeds landing execution w t := by
  intro pre member
  obtain ⟨item, seen, hashedIt⟩ := List.mem_filterMap.mp member
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨item, ?_, hashedIt⟩))
  exact CallView.mem_everywhere_append.mpr (.inr seen)

section
open Blanc.Lift.UniswapV4 PositionManager.GasCallback
open PoolManager.GasModify (cw)

/-- **What an actual removal site owes the two takes, but the takes' stages and words.** At the
removal site of the actual callback of a request frame run with the entry facts inside `root`'s
scope, with seeds listing what the manager hashed in what `root` tried: the site's gas measure
fits 63 bits, the removal child is tracked by the seeds, and the two take sites are the payments
recorded under `root`, given each take's stage at `after`, the TAKE_PAIR's selected recipient
`r`, and its currencies (a token first currency `B0`'s, the second `B`'s). -/
theorem Lp.removalPaymentSite_of_scope {root : CallMade} {W : World} {ctx : CallContext}
    {s : Frame.State} {G : Nat} {t : U256} {x min0 min1 : Nat} {rword r : Address} {B0 B : RuleBook}
    {seeds : List Bytes} {callback : Frame} {state : Frame.State} {site : Frame.Running} {access : Nat}
    {after : World} {e : Except Fault Frame.Exit} {run : Frame.Run ⟨0, ctx, s⟩ (.exit e)}
    (facts : FrameEntryFacts ⟨_, e, run⟩)
    (scope : ∀ i ∈ ownCalls (tried run), i ∈ ownCalls root.inside)
    (hashed : ∀ pre ∈ hashedBy manager [root.attempt], pre ∈ seeds)
    (atSite : Lp.NegativeRemovalSite W ctx G t x min0 min1 rword callback state site access)
    (actual : Lp.ActualCallback ⟨0, ctx, s⟩ callback state)
    (stage0 : TakePairStage site.context after (cw site.context 0x224)
      (takePairRecipient site.context after (cw site.context 0x264)))
    (stage1 : TakePairStage site.context after (cw site.context 0x244)
      (takePairRecipient site.context after (cw site.context 0x264)))
    (recipient : takePairRecipient site.context after (cw site.context 0x264) = r.toU256)
    (token0 : (cw site.context 0x224).and addrMask ≠ 0 →
      (cw site.context 0x224).toAddress = B0.token.addr)
    (token1 : (cw site.context 0x244).toAddress = B.token.addr) :
    Lp.RemovalPaymentSite root W ctx.caller t x min0 min1 r B0 B seeds site access after := by
  obtain ⟨rec, code, _, _, _, _, _, _, _, _, _, _, ⟨walk⟩, _, _, _, _, _, spawned, _⟩ := atSite
  obtain ⟨_, cbRun, cbFacts, cbScope⟩ := actual.scope facts scope (.inr ⟨rec, code⟩)
  have listed : Lp.OwnerScope (Lp.inWithdrawal root) site := by
    intro exit tail c member
    cases Frame.Run.exit_unique cbRun (Frame.Run.append walk tail)
    apply cbScope
    rw [Subsingleton.elim cbRun (Frame.Run.append walk tail), tried_append, ownCalls_append']
    exact List.mem_append_right _ member
  exact ⟨⟨(Frame.Run.Prefix.gasMeasure_le walk).trans_lt cbFacts.entered.gas, recipient, listed⟩,
    ⟨.inl rfl, Lp.spawn_tracked cbFacts cbScope hashed walk spawned⟩, stage0, stage1,
    Lp.EtherTokenPaymentSites.of_reached
      (Lp.etherTokenReachedSites_of_scope cbFacts cbScope hashed walk 0x280 after)
      (by rw [recipient, toAddress_toU256]) token0 token1⟩


/-- **The transaction's call enters with the entry facts**: admitted as the block's next
transaction and run as `execution`, with the manager's code in place where the transaction lands
(`execution_rootEntry`, `transactionStart_rootCode`). -/
theorem Lp.executionEntryFacts {hist : History} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    (admits : AdmittedNext landing tx admitted) (run : IsRunAs landing tx admitted execution)
    (managerInPlace : landing.state.getCode manager = managerCode) :
    FrameEntryFacts ⟨execution.running, execution.outcome, execution.run⟩ := by
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  have root := Proof.execution_rootEntry admits run
  obtain ⟨_, _, ⟨prepares, _, framed⟩, entry⟩ := run
  exact root.facts (transactionStart_rootCode noGas managerInPlace prepares framed entry).1

/-- **The currency words of the removal's callback**: the TAKE_PAIR's first currency word names
the first book's token when it is not ether, and its second the second book's token. -/
theorem Lp.removalCurrencyWords {C : CallContext} {W : World} {t : U256} {x min0 min1 : Nat}
    {rword c0 : Address} {B0 B : RuleBook} (packet : C.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) rword)
    (currency0 : Lp.currency W t 0 = c0) (currency1 : Lp.currency W t 1 = B.token.addr)
    (book0 : c0 ≠ 0 → B0.token.addr = c0) :
    ((cw C 0x224).and addrMask ≠ 0 → (cw C 0x224).toAddress = B0.token.addr) ∧
      (cw C 0x244).toAddress = B.token.addr := by
  obtain ⟨word0, word1⟩ := withdrawalCallback_currencyWords packet currency0 currency1
  refine ⟨fun token0 => ?_, by rw [word1, toAddress_toU256]⟩
  rw [word0, and_mask160_addr] at token0
  rw [word0, toAddress_toU256]
  refine (book0 fun zero => token0 ?_).symm
  rw [zero]
  rfl

/-- **The recipient the removal's callback pays**, read where the removal returns: the request's
word resolves to `r`, the sender's alias through the position manager's lock word, which the
removal (a call-free frame running as the manager) leaves as the callback found it. -/
theorem Lp.removalRecipient {W after : World} {a rword r : Address} {t delta fees : U256}
    {x min0 min1 access charge : Nat} {site : Frame.Running}
    (hposm : W.state.getCode Posm.addr = Posm.code) (rec : site.context.recipient = Posm.addr)
    (packet : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) rword)
    (paid : Lp.RecipientResolves (· = a) rword r) :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access
    child.message.context.recipient = manager → child.checkpoint.world = Lp.callbackWorld W a →
    ChildKeeps child (CallView.CallsAre · []) →
    NegativeModifyCallbackReceipt site child delta fees after charge →
    takePairRecipient site.context after (cw site.context 0x264) = r.toU256 := by
  intro child childRec childWorld quiet receipt
  obtain ⟨_, _, _, _, running, out, _, _, _, _, entered, ⟨c⟩, settled, _⟩ := receipt
  have plain : child.message.kind = .call := rfl
  have value : child.message.context.value = 0 := rfl
  have unchanged : child.message.transfer child.checkpoint.world = .ok child.checkpoint.world := by
    simp only [Message.transfer, value, ne_self_iff_false, and_false, ↓reduceIte]
  have entry := Except.ok.inj (unchanged.symm.trans ((enter_call_world plain).1 running entered))
  have notPosm : child.message.context.recipient ≠ Posm.addr := by rw [childRec]; decide +kernel
  have prot : running.state.world.state.Protected Posm.addr := by
    refine protected_of_code ?_
    change (running.state.world.state.getCode Posm.addr).size ≠ 0
    rw [← entry, childWorld, Lp.callbackWorld_state, hposm]
    exact Posm.code_size_ne
  have kept := callFree_frame_keeps_account entered c
    (CallView.NoCallItems.of_callsAre_nil (quiet running entered _ c)) notPosm prot settled
  have lockAt : (after.transientStorage.getD site.context.recipient .empty).get
      PositionManager.GasToCall.lockKey = a.toU256 := by
    have read := (Lp.callback_reads (ctx := site.context) W a t x (min0 := min0) (min1 := min1) rec).lock
    rw [rec] at read ⊢
    rw [kept.transient, ← entry, childWorld]
    exact read
  exact withdrawalCallback_takeRecipient packet (paid.mono fun named => named ▸ lockAt)

end

section
open Blanc.Lift.UniswapV4 PositionManager.GasCallback
open PoolManager.GasModify (cw tget accountDeltaWorld accountDeltaCountWorld)

/-- **An account-delta posting leaves every other transient word of the account**: it writes the
posted key and the delta count only. -/
theorem Lp.tget_accountDeltaWorld_other (W : World) (C : CallContext) {key signed k : U256}
    (hkey : k ≠ key) (hcount : k ≠ PoolManager.countSlotU256) :
    tget (accountDeltaWorld W C key signed) C k = tget W C k := by
  unfold accountDeltaWorld
  split
  · rfl
  unfold accountDeltaCountWorld
  dsimp only
  have posted : tget (tstoreWorld W C.recipient key (tget W C key + signed)) C k = tget W C k := by
    unfold tget tstoreWorld
    exact getD_setStorageValue_other _ _ hkey _
  split
  · unfold tget tstoreWorld at posted ⊢
    rw [getD_setStorageValue_other _ _ hcount]
    exact posted
  split
  · unfold tget tstoreWorld at posted ⊢
    rw [getD_setStorageValue_other _ _ hcount]
    exact posted
  · exact posted

/-- **The world a removal returns in is determined by its receipt**: two receipts of the same
removal child name the same world. -/
theorem Lp.receipt_world_unique {site : Frame.Running} {child : Frame} {d f d' f' : U256}
    {A A' : World} {c c' : Nat}
    (h : NegativeModifyCallbackReceipt site child d f A c)
    (h' : NegativeModifyCallbackReceipt site child d' f' A' c') : A = A' := by
  obtain ⟨_, _, _, _, running, out, G, meter, sub, trail, entered, ⟨run⟩, settled, _⟩ := h
  obtain ⟨_, _, _, _, running', out', G', meter', sub', trail', entered', ⟨run'⟩, settled', _⟩ := h'
  cases entered.symm.trans entered'
  have same := Frame.Run.exit_unique run run'
  rw [Except.ok.inj same, settled'] at settled
  injection settled with settled
  injection settled with _ _ _ world
  exact world.symm

/-- The accounting conditions of a removal hold their tail at some world. -/
theorem Lp.NegativeModifyCore.tail_exists {W : World} {a : Address} {t : U256} {x min0 min1 : Nat}
    {site : Frame.Running} {access : Nat} {tail : Frame → World → U256 → Nat → Prop}
    (core : Lp.NegativeModifyCore W a t x min0 min1 site access tail) :
    ∃ A low c, tail (modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access) A low c := by
  unfold Lp.NegativeModifyCore at core
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, tail⟩ := core
  exact ⟨_, _, _, tail⟩

end

section
open Blanc.Lift.UniswapV4 PoolManager.GasModify PositionManager.GasCallback
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)

/-- **The removal keeps the manager's lock flag**: the accounting conditions of a removal hold
their tail with the flag where the removal returns as where its child starts, when the two keys
the callback's TAKE_PAIR reads are not the flag's (the removal posts only those keys and the
count, and writes storage otherwise). -/
theorem Lp.NegativeModifyCore.unlockKept {W : World} {a : Address} {t : U256} {x min0 min1 : Nat}
    {recipient : Address} {site : Frame.Running} {access : Nat}
    {tail : Frame → World → U256 → Nat → Prop}
    (sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) recipient) :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access
    child.message.context.calldata = Lp.modifyCalldata W t x →
    currencyDeltaKey site.context (cw site.context 0x224) ≠ PoolManager.GasUnlock.unlockKey →
    currencyDeltaKey site.context (cw site.context 0x244) ≠ PoolManager.GasUnlock.unlockKey →
    Lp.NegativeModifyCore W a t x min0 min1 site access tail →
    Lp.NegativeModifyCore W a t x min0 min1 site access fun child' after low c =>
      tail child' after low c ∧
        tget after child'.message.context PoolManager.GasUnlock.unlockKey =
          tget child'.checkpoint.world child'.message.context PoolManager.GasUnlock.unlockKey := by
  intro child childPacket unlock0 unlock1 core
  unfold Lp.NegativeModifyCore at core ⊢
  let C := child.message.context
  let V := child.checkpoint.world
  let d := U256.signextend 0xf (cw C 0xe4)
  let base := poolSlot C
  let lo := U256.signextend 2 (cw C 0xa4)
  let up := U256.signextend 2 (cw C 0xc4)
  let salt := cw C 0x104
  let slot := PoolManager.positionSlot base C.caller lo up salt
  let tickWorld := tickFlagsWorld V C
  let tickMemory := tickFlagsMemory V C
  let old := sget tickWorld C slot
  let liq := old.and PoolManager.mask128W
  let in0 := PoolManager.insideWord tickWorld C.recipient base lo up 1
  let in1 := PoolManager.insideWord tickWorld C.recipient base lo up 2
  let scratch := insideScratch (insideScratch tickMemory base lo) base up
  let m := positionLoadMemory (positionKeyMemory scratch C.caller lo up salt)
    (PoolManager.positionKey C.caller lo up salt) base
  let written := sstoreWorld tickWorld C.recipient slot
    (positionLiquidityStoreWord old (positionLiquiditySum old d))
  let checkpoints := positionCheckpointWorld written C.recipient slot in0 in1
  let lower := m.wordAt 0x280
  let upper := m.wordAt 0x2c0
  let W1 := if lower = 0 then checkpoints
    else clearTickWorld checkpoints C.recipient (PoolManager.tickSlot base lo)
  let m1 := if lower = 0 then m else insideScratch m base lo
  let W2 := if upper = 0 then W1
    else clearTickWorld W1 C.recipient (PoolManager.tickSlot base up)
  let m2 := if upper = 0 then m1 else insideScratch m1 base up
  let slot0 := sget W2 C base
  let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
  let key := PoolManager.poolLiquiditySlot (m2.wordAt 0x80)
  let current := sget W2 C key
  let new := positionLiquiditySum current d
  let finalWorld := if tick.toInt < lo.toInt then W2
    else if tick.toInt < up.toInt then
      sstoreWorld W2 C.recipient key (positionLiquidityStoreWord current new)
    else W2
  let events := modifyEventMemory m2
  let key0 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0)
  let key1 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0)
  let currency0 := cw site.context 0x224
  let currency1 := cw site.context 0x244
  obtain ⟨a0, a1, owed, ticks, lowerAligned, upperAligned, positionFits, fits0, fits1,
      belowMath, insideMath, aboveMath, highFits, lowFits, keys, keyCount0, keyCount1,
      empty0, empty1, countEmpty, tailGoal⟩ := core
  have callbackWord0 : currency0 = (Lp.poolKey W t).currency0.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x224) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_wordWith t x min0 min1 _ _ recipient 0x224 17 _ (by decide +kernel) rfl
  have callbackWord1 : currency1 = (Lp.poolKey W t).currency1.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x244) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_wordWith t x min0 min1 _ _ recipient 0x244 18 _ (by decide +kernel) rfl
  have modWord0 : cw C 0x4 = currency0.and addrMask := by
    rw [callbackWord0, and_mask160_addr]
    exact Lp.modify_cw W t x childPacket 0x4 0 _ (by decide +kernel) rfl
  have modWord1 : cw C 0x24 = currency1.and addrMask := by
    rw [callbackWord1, and_mask160_addr]
    exact Lp.modify_cw W t x childPacket 0x24 1 _ (by decide +kernel) rfl
  have sameMemory : positionFeeEntryMemory C tickMemory = m := rfl
  obtain ⟨memorySize, _, _, _, _, word0, word1⟩ := positionFeeMemory_facts V C true
  have memoryPaid : m.size = 864 :=
    Eq.mp (congrArg (fun mem : Memory => mem.size = 864) sameMemory) memorySize
  have mWord0 : m.wordAt 0xa0 = currency0.and addrMask :=
    (Eq.mp (congrArg (fun mem : Memory => mem.wordAt 0xa0 = cw C 0x4) sameMemory) word0).trans modWord0
  have mWord1 : m.wordAt 0xc0 = currency1.and addrMask :=
    (Eq.mp (congrArg (fun mem : Memory => mem.wordAt 0xc0 = cw C 0x24) sameMemory) word1).trans modWord1
  obtain ⟨_, keeps⟩ := clearTicks_memory_keeps (m := m) base lo up memoryPaid
  change ∀ i : Nat, 64 ≤ i → m2.wordAt i = m.wordAt i at keeps
  have event0 : events.wordAt 0xa0 = currency0.and addrMask :=
    (modifyEventMemory_wordAt m2 0xa0 (by decide)).trans ((keeps 0xa0 (by decide)).trans mWord0)
  have event1 : events.wordAt 0xc0 = currency1.and addrMask :=
    (modifyEventMemory_wordAt m2 0xc0 (by decide)).trans ((keeps 0xc0 (by decide)).trans mWord1)
  have payer : C.caller = site.context.recipient := rfl
  have mapped0 : key0 = currencyDeltaKey site.context currency0 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0) = _
    rw [payer, event0]
    exact PositionManager.GasCallback.takePair_debitSlot site.context currency0
  have mapped1 : key1 = currencyDeltaKey site.context currency1 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0) = _
    rw [payer, event1]
    exact PositionManager.GasCallback.takePair_debitSlot site.context currency1
  have preserved : finalWorld.transientStorage = V.transientStorage :=
    modifyNegative_storagePrefix_transientStorage V C slot
      (positionLiquidityStoreWord old (positionLiquiditySum old d)) in0 in1 base lo up lower upper
      tick key (positionLiquidityStoreWord current new)
  have countFlag : PoolManager.GasUnlock.unlockKey ≠ PoolManager.countSlotU256 := by decide +kernel
  refine ⟨a0, a1, owed, ticks, lowerAligned, upperAligned, positionFits, fits0, fits1,
    belowMath, insideMath, aboveMath, highFits, lowFits, keys, keyCount0, keyCount1,
    empty0, empty1, countEmpty, tailGoal, ?_⟩
  rw [Lp.tget_accountDeltaWorld_other (key := key1) (k := PoolManager.GasUnlock.unlockKey) _ _
      (fun e => unlock1 (e.trans mapped1).symm) countFlag,
    Lp.tget_accountDeltaWorld_other (key := key0) (k := PoolManager.GasUnlock.unlockKey) _ _
      (fun e => unlock0 (e.trans mapped0).symm) countFlag]
  exact congrArg (fun rows : TransientStorage => (rows.getD C.recipient .empty).get
    PoolManager.GasUnlock.unlockKey) preserved

end

section
open Blanc.Lift.UniswapV4 PositionManager.GasCallback
open PoolManager.GasModify (cw tget)
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)

/-- The manager's lock flag is raised where the callback is entered. -/
theorem Lp.tget_callbackWorld_unlockKey {C : CallContext} (W : World) (a : Address)
    (hrec : C.recipient = manager) :
    tget (Lp.callbackWorld W a) C PoolManager.GasUnlock.unlockKey = 1 := by
  unfold tget Lp.callbackWorld Lp.unlockedWorld tstoreWorld
  rw [hrec]
  exact getD_setStorageValue_self _ _ _ _

/-- **What a positive removal leaves the callback's two takes, at the actual site.** At a removal
site of a withdrawal's callback, with the books at `W` (as `Lp.negativeModifyCore_of_books`
takes them), where the removal returns as its receipt says: the removal child made no calls,
every account's code and the position manager's account are as at `W`, the two TAKE_PAIR keys
are not the delta count's, the position is removed exactly, each take's credit reads signed as
what the token is owed on its side, and the manager's lock flag is still raised. -/
theorem Lp.negativeSiteFacts {S : List Bytes} {Gh : Proof.Ghost} {W : World} {a : Address} {M : Nat}
    {t : U256} {x min0 min1 : Nat} {rword : Address} {site : Frame.Running} {access : Nat}
    {after : World}
    (hx : 0 < x) (hpart : x ≤ Lp.liquidity W t)
    (related : Proof.RelOn S W Gh) (positionListed : ∀ pre ∈ (Lp.position W t).readPre, pre ∈ S)
    (owedFits : ∀ i : Fin 2, Lp.owed W t x i < 2 ^ 127)
    (facts : Headline.LockFactsOn S W) (hlocked : Locked W)
    (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre Posm.addr (Lp.poolKey W t).currency0 ∈ S)
    (tracked1 : deltaPre Posm.addr (Lp.poolKey W t).currency1 ∈ S)
    (apart : Lp.WordsApart W t) (hmgr : W.state.getCode manager = managerCode)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t)) (siteStatic : site.context.isStatic = false)
    (siteRec : site.context.recipient = Posm.addr)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) rword)
    (request : Req site.context (Lp.valsWith W a t x min0 min1)) :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access
    child.message.context.caller = Posm.addr → child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t x →
    child.checkpoint.world = Lp.callbackWorld W a →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    78567 ≤ M → M ≤ 363165 → M ≤ child.message.gas →
    PoolManager.GasModify.negativeModifyBudget child.checkpoint.world child.message.context ≤ M →
    (∃ delta fees charge, NegativeModifyCallbackReceipt site child delta fees after charge) →
    ChildKeeps child (CallView.CallsAre · []) ∧
      (∀ b : Address, (after.state.get b).code = (W.state.get b).code) ∧
      after.state.get Posm.addr = W.state.get Posm.addr ∧
      currencyDeltaKey site.context (cw site.context 0x224) ≠ PoolManager.countSlotU256 ∧
      currencyDeltaKey site.context (cw site.context 0x244) ≠ PoolManager.countSlotU256 ∧
      Lp.RemovedExactly W t x after ∧
      (takePairCredit site.context after (cw site.context 0x224)).toInt = Lp.owed W t x 0 ∧
      (takePairCredit site.context after (cw site.context 0x244)).toInt = Lp.owed W t x 1 ∧
      (after.transientStorage.getD managerWord.toAddress .empty).get
        PoolManager.GasUnlock.unlockKey ≠ 0 ∧
      Lp.OthersKept manager (Lp.callbackWorld W a) after := by
  intro child childCaller childRec childPacket childWorld spawned prefixGas within enough budget ⟨_, _, _, given⟩
  have core := Lp.negativeModifyCore_of_books (a := a) (access := access)
      (by decide +kernel : Posm.addr ≠ manager) hx hpart related
    positionListed owedFits facts hlocked preApart tracked0 tracked1 apart sitePacket
    childCaller childRec childPacket childWorld
  obtain ⟨key0Eq, key1Eq⟩ := Lp.takeKey_eq siteRec sitePacket
  have u0 : currencyDeltaKey site.context (cw site.context 0x224) ≠ PoolManager.GasUnlock.unlockKey := by
    rw [key0Eq]
    exact (deltaWord_ne_constants preApart tracked0).2
  have u1 : currencyDeltaKey site.context (cw site.context 0x244) ≠ PoolManager.GasUnlock.unlockKey := by
    rw [key1Eq]
    exact (deltaWord_ne_constants preApart tracked1).2
  have core3 := Lp.callback_negativeModify_settleKeepFeesQuietKept hx hmgr quiet siteStatic sitePacket
    request.fork (quiet.caller_ne childCaller) childRec childPacket childWorld spawned prefixGas enough budget
    (Lp.NegativeModifyCore.exact hx apart sitePacket childCaller childRec childPacket childWorld
      (Lp.NegativeModifyCore.unlockKept sitePacket childPacket u0 u1 core))
  obtain ⟨A, _, _, delta, _, _, _, receipt, keeps, _, _, _, _, _, k0c, k1c, codes, posm, others,
    ⟨exactly, tie, _⟩, _, unl⟩ := core3.tail_exists
  replace receipt := receipt.receipt within
  have same : after = A := Lp.receipt_world_unique given receipt
  subst same
  have read0 := receipt.2.1
  have read1 := receipt.2.2.1
  have parts := tie delta read0 read1
  have credit0 : takePairCredit site.context after (cw site.context 0x224) =
      delta.arithmeticShiftRight 128 := by
    unfold takePairCredit
    rw [managerWord_toAddress, ← childRec]
    exact read0
  have credit1 : takePairCredit site.context after (cw site.context 0x244) =
      U256.signextend 0xf delta := by
    unfold takePairCredit
    rw [managerWord_toAddress, ← childRec]
    exact read1
  refine ⟨keeps, codes, posm, k0c, k1c, exactly, ?_, ?_, ?_, others⟩
  · rw [credit0, ← (balanceDeltaPart_word delta).1]
    exact parts 0
  · rw [credit1, ← (balanceDeltaPart_word delta).2]
    exact parts 1
  · rw [managerWord_toAddress, ← childRec]
    change tget after child.message.context PoolManager.GasUnlock.unlockKey ≠ 0
    rw [unl, childWorld, Lp.tget_callbackWorld_unlockKey W a childRec]
    decide

end

section
open Blanc.Lift.UniswapV4 PoolManager.GasModify PositionManager.GasCallback
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)

/-- Two account-delta postings leave every other transient word of the account. -/
theorem Lp.tget_twoPosts (w0 : World) (C : CallContext) {k0 k1 h l k : U256}
    (hk0 : k ≠ k0) (hk1 : k ≠ k1) (hcount : k ≠ PoolManager.countSlotU256) :
    tget (accountDeltaWorld (accountDeltaWorld w0 C k0 h) C k1 l) C k = tget w0 C k :=
  (Lp.tget_accountDeltaWorld_other _ C hk1 hcount).trans
    (Lp.tget_accountDeltaWorld_other w0 C hk0 hcount)

/-- **A removal keeps every account's code**: where the removal returns, an account whose code
was not empty where its child started holds the same code (`spine_keep_code`). -/
theorem Lp.receipt_code {site : Frame.Running} {child : Frame} {d f : U256} {after : World}
    {c : Nat} {b : Address} {code : ByteArray}
    (plain : child.message.kind = .call) (value : child.message.context.value = 0)
    (receipt : NegativeModifyCallbackReceipt site child d f after c)
    (hsize : code.size ≠ 0) (hc : child.checkpoint.world.state.getCode b = code) :
    after.state.getCode b = code := by
  obtain ⟨_, _, _, _, running, out, _, _, _, _, entered, ⟨run⟩, settled, _⟩ := receipt
  have unchanged : child.message.transfer child.checkpoint.world = .ok child.checkpoint.world := by
    simp only [Message.transfer, value, ne_self_iff_false, and_false, ↓reduceIte]
  have entry := Except.ok.inj (unchanged.symm.trans ((enter_call_world plain).1 running entered))
  rw [(settle_world settled).1 plain]
  exact (spine_keep_code run hsize (by rw [← entry]; exact hc)).2 _ rfl

/-- **What a zero removal (fees only) leaves the callback's two takes, at the actual site**:
`Lp.negativeSiteFacts` for an amount of `0`, from the books as `Lp.zeroModifyBooks_of_books`
takes them. -/
theorem Lp.zeroSiteFacts {S : List Bytes} {Gh : Proof.Ghost} {W : World} {a : Address}
    {t : U256} {rword : Address} {site : Frame.Running} {access G g g0 g1 : Nat}
    {after : World}
    (holds : 0 < Lp.liquidity W t)
    (related : Proof.RelOn S W Gh) (positionListed : ∀ pre ∈ (Lp.position W t).readPre, pre ∈ S)
    (feesFit : ∀ i : Fin 2, Lp.feesOwed W t i < 2 ^ 127)
    (facts : Headline.LockFactsOn S W) (hlocked : Locked W)
    (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre Posm.addr (Lp.poolKey W t).currency0 ∈ S)
    (tracked1 : deltaPre Posm.addr (Lp.poolKey W t).currency1 ∈ S)
    (apart : Lp.WordsApart W t) (hmgr : W.state.getCode manager = managerCode)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    {M T0 : Nat} (within : Lp.ModifyWithin W a t 0 M)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1) ≤ G)
    (callbackFloor : except64th (except64th (G - 4258) - 1190) ≤ g)
    (siteStatic : site.context.isStatic = false)
    (siteRec : site.context.recipient = Posm.addr)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) rword)
    (request : Req site.context (Lp.vals W a t 0)) :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.vals W a t 0) site.state.machine.gasLeft access
    except64th (g - 21471) ≤ child.message.gas →
    child.message.context.caller = Posm.addr → child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t 0 →
    child.checkpoint.world = Lp.callbackWorld W a →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    (∃ delta fees charge, NegativeModifyCallbackReceipt site child delta fees after charge) →
    ChildKeeps child (CallView.CallsAre · []) ∧
      currencyDeltaKey site.context (cw site.context 0x224) ≠ PoolManager.countSlotU256 ∧
      currencyDeltaKey site.context (cw site.context 0x244) ≠ PoolManager.countSlotU256 ∧
      Lp.RemovedExactly W t 0 after ∧
      (takePairCredit site.context after (cw site.context 0x224)).toInt = Lp.owed W t 0 0 ∧
      (takePairCredit site.context after (cw site.context 0x244)).toInt = Lp.owed W t 0 1 ∧
      (after.transientStorage.getD managerWord.toAddress .empty).get
        PoolManager.GasUnlock.unlockKey ≠ 0 ∧
      Lp.OthersKept manager (Lp.callbackWorld W a) after := by
  intro child childFloor childCaller childRec childPacket childWorld spawned
    ⟨delta, fees, charge, given⟩
  have books := Lp.zeroModifyBooks_of_books (a := a) (access := access)
      (by decide +kernel : Posm.addr ≠ manager) holds related
    positionListed feesFit facts hlocked preApart tracked0 tracked1 sitePacket
    childCaller childRec childPacket childWorld
  obtain ⟨key0Eq, key1Eq⟩ := Lp.takeKey_eq (x := 0) (min0 := 0) (min1 := 0) siteRec sitePacket
  have u0 : currencyDeltaKey site.context (cw site.context 0x224) ≠ PoolManager.GasUnlock.unlockKey := by
    rw [key0Eq]
    exact (deltaWord_ne_constants preApart tracked0).2
  have u1 : currencyDeltaKey site.context (cw site.context 0x244) ≠ PoolManager.GasUnlock.unlockKey := by
    rw [key1Eq]
    exact (deltaWord_ne_constants preApart tracked1).2
  have enough : 75573 ≤ child.message.gas := by
    have := (Lp.removalGrant within hgas callbackFloor).trans childFloor
    have := within.1
    omega
  obtain ⟨zr, keeps, -, -⟩ := Lp.callback_zeroModify_settleQuiet (access := access) hmgr quiet
    siteStatic sitePacket request.fork (quiet.caller_ne childCaller) childRec childPacket childWorld spawned enough books
  have same := Lp.receipt_world_unique given zr
  have others : Lp.OthersKept manager (Lp.callbackWorld W a) after := by
    have kept : Lp.OthersKept child.message.context.recipient child.checkpoint.world after := by
      rw [same]
      exact ((Lp.othersKept_positionCheckpointWorld _ _ _ _ _).trans
        (Lp.othersKept_accountDeltaWorld _ _ _ _ _)).trans (Lp.othersKept_accountDeltaWorld _ _ _ _ _)
    exact fun b hb => (kept b (by rw [childRec]; exact hb)).trans (by rw [childWorld])
  -- The two credits and the removal, read off the books.
  obtain ⟨_, read0, read1, _, running, out, _, _, _, _, entered, ⟨c⟩, settled, _⟩ := given
  obtain ⟨delta', fees', _, _, after', _, _, res, exactly, tie, _⟩ :=
    Lp.ZeroModifyBooks.exact apart sitePacket childCaller childRec childPacket childWorld books
      (Lp.zeroModifyBooks_returns hmgr quiet within hgas callbackFloor siteStatic sitePacket request
        childFloor childCaller childRec childPacket childWorld books entered c)
  have res' : settle child (.finished (delta.toBytes ++ fees.toBytes) out) = _ := res
  rw [settled] at res'
  injection res' with res
  injection res with bytes _ _ world
  subst world
  obtain ⟨deltaBytes, _⟩ := List.append_inj bytes (by rw [U256.length_toBytes, U256.length_toBytes])
  have deltaEq : delta = delta' := by
    rw [← U256.toU256_toBytes delta, deltaBytes, U256.toU256_toBytes]
  subst deltaEq
  obtain ⟨keys, keyCount0, keyCount1⟩ : currencyDeltaKey site.context (cw site.context 0x224) ≠
      currencyDeltaKey site.context (cw site.context 0x244) ∧
      currencyDeltaKey site.context (cw site.context 0x224) ≠ PoolManager.countSlotU256 ∧
      currencyDeltaKey site.context (cw site.context 0x244) ≠ PoolManager.countSlotU256 := by
    unfold Lp.ZeroModifyBooks at books
    obtain ⟨_, _, _, _, keys, keyCount0, keyCount1, _⟩ := books
    exact ⟨keys, keyCount0, keyCount1⟩
  -- The removal posts only the two TAKE_PAIR keys and the count.
  let C := child.message.context
  have R : Lp.ModifyWords W t 0 C := Lp.modifyWords childCaller childRec childPacket
  obtain ⟨_, _, _, _, _, currencyMem0, currencyMem1⟩ :=
    positionFeeMemory_facts child.checkpoint.world C false
  have callbackWord0 : cw site.context 0x224 = (Lp.poolKey W t).currency0.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x224) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_word t 0 _ _ rword 0x224 17 _ (by decide +kernel) rfl
  have callbackWord1 : cw site.context 0x244 = (Lp.poolKey W t).currency1.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x244) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_word t 0 _ _ rword 0x244 18 _ (by decide +kernel) rfl
  have payer : C.caller = site.context.recipient := rfl
  have mapped0 : PoolManager.deltaSlotU256 C.caller.toU256
      ((modifyEventMemory (freshZeroPositionMemory C)).wordAt 0xa0) =
      currencyDeltaKey site.context (cw site.context 0x224) := by
    rw [modifyEventMemory_wordAt _ 0xa0 (by decide),
      show (freshZeroPositionMemory C).wordAt 0xa0 = cw C 0x4 from currencyMem0, R.currency0, payer,
      show (Lp.poolKey W t).currency0.toU256 = (cw site.context 0x224).and addrMask from by
        rw [callbackWord0, and_mask160_addr]]
    exact PositionManager.GasCallback.takePair_debitSlot site.context _
  have mapped1 : PoolManager.deltaSlotU256 C.caller.toU256
      ((modifyEventMemory (freshZeroPositionMemory C)).wordAt 0xc0) =
      currencyDeltaKey site.context (cw site.context 0x244) := by
    rw [modifyEventMemory_wordAt _ 0xc0 (by decide),
      show (freshZeroPositionMemory C).wordAt 0xc0 = cw C 0x24 from currencyMem1, R.currency1, payer,
      show (Lp.poolKey W t).currency1.toU256 = (cw site.context 0x244).and addrMask from by
        rw [callbackWord1, and_mask160_addr]]
    exact PositionManager.GasCallback.takePair_debitSlot site.context _
  have countFlag : PoolManager.GasUnlock.unlockKey ≠ PoolManager.countSlotU256 := by decide +kernel
  have parts := tie
  refine ⟨keeps, keyCount0, keyCount1, exactly, ?_, ?_, ?_, others⟩
  · have credit : takePairCredit site.context after (cw site.context 0x224) =
        delta.arithmeticShiftRight 128 := by
      unfold takePairCredit
      rw [managerWord_toAddress, ← childRec]
      exact read0
    rw [credit, ← (balanceDeltaPart_word delta).1]
    exact parts 0
  · have credit : takePairCredit site.context after (cw site.context 0x244) =
        U256.signextend 0xf delta := by
      unfold takePairCredit
      rw [managerWord_toAddress, ← childRec]
      exact read1
    rw [credit, ← (balanceDeltaPart_word delta).2]
    exact parts 1
  · rw [managerWord_toAddress, ← childRec]
    change tget after C PoolManager.GasUnlock.unlockKey ≠ 0
    rw [same]
    refine ne_of_eq_of_ne (Lp.tget_twoPosts _ _ (fun e => u0 (e.trans mapped0).symm)
      (fun e => u1 (e.trans mapped1).symm) countFlag) ?_
    change tget child.checkpoint.world C PoolManager.GasUnlock.unlockKey ≠ 0
    rw [childWorld, Lp.tget_callbackWorld_unlockKey W a childRec]
    decide

end

section
open Blanc.Lift.UniswapV4 PoolManager.GasModify PositionManager.GasCallback
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)
open Proof

/-- **The ether invariant reads its seeds by membership only.** -/
theorem Headline.EtherState.congr {S S' : List Bytes} (same : ∀ x, x ∈ S ↔ x ∈ S') {U : Int}
    {w : World} {M : Nat} (h : EtherState S U w M) : EtherState S' U w M := by
  obtain ⟨facts, unposted, G, related, le⟩ := h
  refine ⟨⟨by rw [facts.count, nonzeroDeltas_congr same], fun locked x member =>
      facts.lockedZero locked x ((deltaPresOf_congr same x).mp member)⟩,
    unposted, G, relOn_congr same related, ?_⟩
  rw [book_congr same]
  exact le

/-- **The ether invariant at the callback's world**, from the invariant where the request starts
with the manager locked there: as `TokenState.callbackWorld`, raising the two locks writes no word
the books read, and leaves the manager's ether as it was. -/
theorem Headline.EtherState.callbackWorld {S : List Bytes} {W : World} (a : Address)
    (h : EtherState S 0 W 0) (locked : Locked W) (apart : PreApart (S ++ constantPres)) :
    EtherState S 0 (Lp.callbackWorld W a) 0 := by
  obtain ⟨facts, -, G, related, le⟩ := h
  have delta : ∀ x ∈ deltaPresOf S,
      tload manager (Lp.callbackWorld W a) (hashSlot x 0) = tload manager W (hashSlot x 0) := by
    intro x member
    obtain ⟨inS, -, eq⟩ := mem_deltaPresOf_iff.mp member
    rw [← eq] at inS ⊢
    exact Lp.tload_callbackWorld W a (deltaWord_ne_constants apart inS).2
  have words : ∀ k, sload manager (Lp.callbackWorld W a) k = sload manager W k := fun _ => rfl
  have count : deltaCount (Lp.callbackWorld W a) = deltaCount W := by
    unfold deltaCount
    rw [Lp.tload_callbackWorld W a (by
      rw [← PoolManager.countSlotU256_eq]
      decide +kernel)]
  have nonzero : nonzeroDeltas S (Lp.callbackWorld W a) = nonzeroDeltas S W := by
    unfold nonzeroDeltas
    rw [List.filter_congr fun x member => by rw [delta x member]]
  refine ⟨⟨count.trans (facts.count.trans nonzero.symm), fun _ x member =>
      (delta x member).trans (facts.lockedZero locked x member)⟩,
    fun _ => rfl, G, relOn_sload words related, ?_⟩
  rw [book_kept_deltas words delta]
  exact le

/-- **The ether invariant where the transaction's call starts**, over its seeds, when currency 0
is ether: the ether arm of `Lp.joinBooks_of_landing` (`v4_ether_block_in_progress`,
`transactionStart_ether`). -/
theorem Lp.etherState_of_landing {hist : History} {freshAt : Nat}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {books : RuleBooks} {held : Holding} {ask : Ask}
    {depth : Nat} {plain : Prop}
    (forks : UnderManagerForks hist) (fresh : FreshAtBlockEnd hist freshAt)
    (admits : AdmittedNext landing tx admitted) (ran : IsRunAs landing tx admitted execution)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask depth plain)
    (ether : held.pool.currency0 = 0)
    (preApart : PreApart (Lp.landingSeeds landing execution execution.running.state.world held.t ++
      constantPres)) :
    EtherState (Lp.landingSeeds landing execution execution.running.state.world held.t) 0
      execution.running.state.world 0 := by
  have apartSeeds : PreApart (managerHashed hist ++ hashedBy manager
      (didSoFar landing ++ [attempt execution]) ++ Lp.positionWords execution.running.state.world held.t ++
        constantPres) :=
    preApart
  have seeds : ∀ x ∈ managerHashed hist, x ∈ managerHashed hist ++
      hashedBy manager (didSoFar landing ++ [attempt execution]) :=
    fun x member => List.mem_append_left _ member
  have soFar : ∀ x ∈ hashedIn ((landing.pre.executions ++ landing.txs.executions).map executionDid),
      x ∈ managerHashed hist ++ hashedBy manager (didSoFar landing ++ [attempt execution]) := by
    intro x member
    obtain ⟨item, seen, hashed⟩ := List.mem_filterMap.mp member
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨item, ?_, hashed⟩)
    exact CallView.mem_everywhere_append.mpr (Or.inl seen)
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  obtain ⟨prepared, f, ⟨prepares, refund, framed⟩, entered⟩ := ran
  have joined := runRecorded_joined landing.preRan landing.txsRan
  have calls := executions_joined landing.pre landing.txs
  have etherSide := behave .token0
  simp only [currencyOf, ether, ↓reduceIte] at etherSide
  obtain ⟨⟨fitsFrom, totalNow, totalLanding⟩, -⟩ := etherSide
  obtain ⟨noRewards, paysNothing⟩ := operationsSoFar_facts landing.block landing.earlier
  obtain ⟨etherCovered, -⟩ := v4_ether_block_in_progress forks fresh fitsFrom seeds apartSeeds
    noGas (before := .init hist.now.state) rfl noRewards (by rw [paysNothing]; omega) joined
    (by rw [calls]; exact Lp.landing_rootsOK landing) (by rw [calls]; exact hashedAmong_of_hashedIn soFar)
  have preparedTotal : totalEther prepared.input.checkpoint.world.state < 2 ^ 127 :=
    lt_of_le_of_lt (transaction_prepare_total prepares) totalLanding
  exact (transactionStart_ether noGas admits prepares (by omega) framed entered etherCovered).1

/-- **A TAKE_PAIR stage from its parts**: the manager's code installed, the credit reading signed
as an amount below `2^127`, its key not the count's, the lock flag raised, a token's code no
delegation designator, and the manager's ether covering an ether credit. -/
theorem Lp.takePairStage_of {ctx : CallContext} {W : World} {cur sel : U256} {n : Nat}
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (credit : (takePairCredit ctx W cur).toInt = n) (fits : n < 2 ^ 127)
    (distinct : currencyDeltaKey ctx cur ≠ PoolManager.countSlotU256)
    (unlocked : (W.transientStorage.getD managerWord.toAddress .empty).get
      PoolManager.GasUnlock.unlockKey ≠ 0)
    (ordinary : takePairCredit ctx W cur ≠ 0 → U256.and cur addrMask ≠ 0 →
      getDelegatedCodeAddress (W.state.get (U256.and cur addrMask).toAddress).code = none)
    (funds : takePairCredit ctx W cur ≠ 0 → U256.and cur addrMask = 0 →
      ¬ (W.state.get managerWord.toAddress).balance < takePairCredit ctx W cur) :
    TakePairStage ctx W cur sel := by
  refine ⟨installed, by rw [credit]; exact Int.natCast_nonneg n, fun _ => ?_, fun _ => distinct,
    fun _ => unlocked, ordinary, funds⟩
  rw [← WordBits.toInt_toNat_of_nonneg (by omega : ¬ (takePairCredit ctx W cur).toInt < 0), credit,
    Int.toNat_natCast]
  exact fits

/-- The removal child at an actual removal site is tracked by the seeds
(as in `Lp.removalPaymentSite_of_scope`). -/
theorem Lp.removalTracked {root : CallMade} {W : World} {ctx : CallContext}
    {s : Frame.State} {G : Nat} {t : U256} {x min0 min1 : Nat} {rword : Address}
    {seeds : List Bytes} {callback : Frame} {state : Frame.State} {site : Frame.Running} {access : Nat}
    {e : Except Fault Frame.Exit} {run : Frame.Run ⟨0, ctx, s⟩ (.exit e)}
    (facts : FrameEntryFacts ⟨_, e, run⟩)
    (scope : ∀ i ∈ ownCalls (tried run), i ∈ ownCalls root.inside)
    (hashed : ∀ pre ∈ hashedBy manager [root.attempt], pre ∈ seeds)
    (atSite : Lp.NegativeRemovalSite W ctx G t x min0 min1 rword callback state site access)
    (actual : Lp.ActualCallback ⟨0, ctx, s⟩ callback state) :
    Lp.TransferTracked seeds (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
      (Lp.valsWith W ctx.caller t x min0 min1) site.state.machine.gasLeft access) := by
  obtain ⟨rec, code, _, _, _, _, _, _, _, _, _, _, ⟨walk⟩, _, _, _, _, _, spawned, _⟩ := atSite
  obtain ⟨_, _, cbFacts, cbScope⟩ := actual.scope facts scope (.inr ⟨rec, code⟩)
  exact ⟨.inl rfl, Lp.spawn_tracked cbFacts cbScope hashed walk spawned⟩

end

section
open Blanc.Lift.UniswapV4 PoolManager.GasModify PositionManager.GasCallback
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)
open Proof

/-- **What an actual removal site owes the two takes, from the books.** At the removal site of
the actual callback of a request frame run with the entry facts inside `root`'s scope, with seeds
listing what the manager hashed in what `root` tried, the books at `W` as the join takes them,
what the position is owed fitting `128` signed bits, the minima met, the currencies' code at `W`
(a token's nonempty and no delegation designator) and, for ether, the ether invariant at the
callback's world: where the removal returns as its receipt says, the site owes the two takes what
`Lp.RemovalPaymentSite` says; every account but the manager's is as where the callback calls the
removal (`Lp.OthersKept`); the TAKE_PAIR pays `r`; and the walks' rules hold at the site. Both
amounts: a positive one (`Lp.negativeSiteFacts`) and `0`, which collects the fees
(`Lp.zeroSiteFacts`). -/
theorem Lp.removalPaymentSite_of_books {root : CallMade} {W : World} {ctx : CallContext}
    {s : Frame.State} {G : Nat} {t : U256} {x min0 min1 g0 g1 : Nat} {rword r c0 : Address}
    {B0 B : RuleBook} {S : List Bytes} {Gh : Proof.Ghost} {callback : Frame} {state : Frame.State}
    {site : Frame.Running} {access : Nat} {after : World} {e : Except Fault Frame.Exit}
    {run : Frame.Run ⟨0, ctx, s⟩ (.exit e)}
    (facts : FrameEntryFacts ⟨_, e, run⟩)
    (scope : ∀ i ∈ ownCalls (tried run), i ∈ ownCalls root.inside)
    (hashed : ∀ pre ∈ hashedBy manager [root.attempt], pre ∈ S)
    (hfork : ctx.block.fork ∈ managerForks)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t)) (holds : 0 < Lp.liquidity W t)
    (hpart : x ≤ Lp.liquidity W t)
    (minima : min0 ≤ Lp.principal W t x 0 ∧ min1 ≤ Lp.principal W t x 1)
    {M T0 : Nat} (within : Lp.ModifyWithin W ctx.caller t x M)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1) ≤ G)
    (related : Proof.RelOn S W Gh) (positionListed : ∀ pre ∈ (Lp.position W t).readPre, pre ∈ S)
    (owedFits : ∀ i : Fin 2, Lp.owed W t x i < 2 ^ 127)
    (lockFacts : Headline.LockFactsOn S W) (hlocked : Locked W)
    (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre Posm.addr (Lp.poolKey W t).currency0 ∈ S)
    (tracked1 : deltaPre Posm.addr (Lp.poolKey W t).currency1 ∈ S)
    (apart : Lp.WordsApart W t)
    (paid : Lp.RecipientResolves (· = ctx.caller) rword r)
    (currency0 : Lp.currency W t 0 = c0) (currency1 : Lp.currency W t 1 = B.token.addr)
    (book0 : c0 ≠ 0 → B0.token.addr = c0)
    (seedsApart : Proof.PreApart (S ++ [deltaPre Posm.addr c0, deltaPre Posm.addr B.token.addr] ++
      constantPres))
    (coded1 : (W.state.getCode B.token.addr).size ≠ 0)
    (plain1 : getDelegatedCodeAddress (W.state.getCode B.token.addr) = none)
    (coded0 : c0 ≠ 0 → (W.state.getCode c0).size ≠ 0)
    (plain0 : c0 ≠ 0 → getDelegatedCodeAddress (W.state.getCode c0) = none)
    (etherAt : c0 = 0 →
      EtherState (S ++ [deltaPre Posm.addr c0, deltaPre Posm.addr B.token.addr]) 0
        (Lp.callbackWorld W ctx.caller) 0 ∧ totalEther (Lp.callbackWorld W ctx.caller).state < 2 ^ 256)
    (atSite : Lp.NegativeRemovalSite W ctx G t x min0 min1 rword callback state site access)
    (actual : Lp.ActualCallback ⟨0, ctx, s⟩ callback state)
    (receipt : ∃ delta fees charge, NegativeModifyCallbackReceipt site
      (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
        (Lp.valsWith W ctx.caller t x min0 min1) site.state.machine.gasLeft access) delta fees after charge) :
    Lp.RemovalPaymentSite root W ctx.caller t x min0 min1 r B0 B S site access after ∧
      Lp.OthersKept manager (Lp.callbackWorld W ctx.caller) after ∧
      (takePairRecipient site.context after (cw site.context 0x264)).toAddress = r ∧
      WalkRules site.context.block.fork := by
  have tracked := Lp.removalTracked facts scope hashed atSite actual
  obtain ⟨rec, code', caller, value, static, _, block, packet, _, callbackFloor, _, _, _, _,
    context, siteLo, _, accessBound, spawned, childWorld⟩ := id atSite
  obtain ⟨delta, fees, charge, given⟩ := receipt
  have siteRec : site.context.recipient = Posm.addr := by rw [context]; exact rec
  have sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) rword := by
    rw [context]
    exact packet
  have siteStatic : site.context.isStatic = false := by rw [context]; exact static
  have request : Req site.context (Lp.valsWith W ctx.caller t x min0 min1) := by
    rw [context]
    exact Lp.callback_reqWith W ctx.caller t x min0 min1 _ _ rword code' (by rw [block]; exact hfork)
      packet value caller
  have childCaller : (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
      (Lp.valsWith W ctx.caller t x min0 min1) site.state.machine.gasLeft access).message.context.caller =
        Posm.addr := siteRec
  have childRec : (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
      (Lp.valsWith W ctx.caller t x min0 min1) site.state.machine.gasLeft access).message.context.recipient =
        manager := managerWord_toAddress
  have childPacket : (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
      (Lp.valsWith W ctx.caller t x min0 min1) site.state.machine.gasLeft access).message.context.calldata =
        Lp.modifyCalldata W t x := Lp.modifyCalldata_vals W ctx.caller t x
  have childFloor : except64th (callback.message.gas - 21471) ≤
      (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
        (Lp.valsWith W ctx.caller t x min0 min1) site.state.machine.gasLeft access).message.gas := by
    show except64th (callback.message.gas - 21471) ≤ except64th (site.state.machine.gasLeft - access)
    refine except64th_mono ?_
    calc callback.message.gas - 21471 = callback.message.gas - 21371 - 100 := by rw [Nat.sub_sub]
      _ ≤ site.state.machine.gasLeft - 100 := Nat.sub_le_sub_right siteLo 100
      _ ≤ site.state.machine.gasLeft - access := Nat.sub_le_sub_left accessBound _
  -- What the removal leaves the two takes.
  have common : ChildKeeps (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
        (Lp.valsWith W ctx.caller t x min0 min1) site.state.machine.gasLeft access)
        (CallView.CallsAre · []) ∧
      currencyDeltaKey site.context (cw site.context 0x224) ≠ PoolManager.countSlotU256 ∧
      currencyDeltaKey site.context (cw site.context 0x244) ≠ PoolManager.countSlotU256 ∧
      Lp.RemovedExactly W t x after ∧
      (takePairCredit site.context after (cw site.context 0x224)).toInt = Lp.owed W t x 0 ∧
      (takePairCredit site.context after (cw site.context 0x244)).toInt = Lp.owed W t x 1 ∧
      (after.transientStorage.getD managerWord.toAddress .empty).get
        PoolManager.GasUnlock.unlockKey ≠ 0 ∧
      Lp.OthersKept manager (Lp.callbackWorld W ctx.caller) after := by
    rcases Nat.eq_zero_or_pos x with hzero | hx
    · subst hzero
      obtain ⟨rfl, rfl⟩ := Lp.minima_zero rfl minima
      exact Lp.zeroSiteFacts holds related positionListed
        (fun i => by rw [← Lp.owed_zero]; exact owedFits i) lockFacts hlocked preApart tracked0
        tracked1 apart hmgr quiet within hgas callbackFloor siteStatic siteRec sitePacket request childFloor
        childCaller childRec childPacket childWorld spawned ⟨delta, fees, charge, given⟩
    · obtain ⟨keeps, -, -, k0, k1, exactly, owed0, owed1, unl, others⟩ := Lp.negativeSiteFacts hx hpart related
        positionListed owedFits lockFacts hlocked preApart tracked0 tracked1 apart hmgr quiet siteStatic
        siteRec sitePacket request childCaller childRec childPacket childWorld spawned within.1 within.2.1
        ((Lp.removalGrant within hgas callbackFloor).trans childFloor)
        (within.budget childCaller childRec childPacket childWorld) ⟨delta, fees, charge, given⟩
      exact ⟨keeps, k0, k1, exactly, owed0, owed1, unl, others⟩
  obtain ⟨keeps, k0, k1, exactly, owed0, owed1, unl, others⟩ := common
  -- Codes where the removal returns.
  have codeAfter : ∀ {b : Address} {code : ByteArray}, code.size ≠ 0 → W.state.getCode b = code →
      after.state.getCode b = code := fun hsize hc =>
    Lp.receipt_code rfl rfl given hsize (by rw [childWorld]; exact hc)
  have installed : (after.state.get managerWord.toAddress).code = PoolManager.code := by
    rw [managerWord_toAddress, PoolManager.code_eq_managerCode]
    exact codeAfter managerCode_size_ne hmgr
  -- The two credits, as the receipt reads them.
  have credit0 : takePairCredit site.context after (cw site.context 0x224) =
      delta.arithmeticShiftRight 128 := by
    unfold takePairCredit
    rw [managerWord_toAddress, ← childRec]
    exact given.2.1
  have amounts : ∀ i : Fin 2, balanceDeltaPart delta.toNat i = (Lp.owed W t x i : Int) := by
    intro i
    match i with
    | 0 => rw [(balanceDeltaPart_word delta).1, ← credit0]; exact owed0
    | 1 =>
      rw [(balanceDeltaPart_word delta).2]
      have credit1 : takePairCredit site.context after (cw site.context 0x244) =
          U256.signextend 0xf delta := by
        unfold takePairCredit
        rw [managerWord_toAddress, ← childRec]
        exact given.2.2.1
      rw [← credit1]
      exact owed1
  obtain ⟨word0, word1⟩ := withdrawalCallback_currencyWords sitePacket currency0 currency1
  have stage0 : TakePairStage site.context after (cw site.context 0x224)
      (takePairRecipient site.context after (cw site.context 0x264)) := by
    refine Lp.takePairStage_of installed owed0 (owedFits 0) k0 unl (fun _ tag => ?_) (fun nonzero tag => ?_)
    · rw [word0, and_mask160_addr] at tag ⊢
      rw [toAddress_toU256]
      have token0 : c0 ≠ 0 := fun zero => tag (by rw [zero]; rfl)
      exact (congrArg getDelegatedCodeAddress (codeAfter (coded0 token0) rfl)).trans (plain0 token0)
    · rw [word0, and_mask160_addr] at tag
      have ether : c0 = 0 := by rw [← toAddress_toU256 c0, tag]; rfl
      obtain ⟨etherState, total⟩ := etherAt ether
      rw [credit0] at nonzero ⊢
      subst ether
      exact negativeRemoval_etherFunds seedsApart currency0 currency1 B.token.addr_ne_zero
        (List.mem_append_right _ List.mem_cons_self)
        (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) (le_refl 0) tracked given
        (by rw [childWorld]; exact total) (by rw [childWorld]; exact etherState) exactly amounts nonzero
  have stage1 : TakePairStage site.context after (cw site.context 0x244)
      (takePairRecipient site.context after (cw site.context 0x264)) := by
    refine Lp.takePairStage_of installed owed1 (owedFits 1) k1 unl (fun _ _ => ?_) (fun _ tag => ?_)
    · rw [word1, and_mask160_addr, toAddress_toU256]
      exact (congrArg getDelegatedCodeAddress (codeAfter coded1 rfl)).trans plain1
    · rw [word1, and_mask160_addr] at tag
      exact absurd (by rw [← toAddress_toU256 B.token.addr, tag]; rfl) B.token.addr_ne_zero
  obtain ⟨token0, token1⟩ := Lp.removalCurrencyWords sitePacket currency0 currency1 book0
  have recipient := Lp.removalRecipient hposm siteRec sitePacket paid childRec childWorld keeps given
  exact ⟨Lp.removalPaymentSite_of_scope facts scope hashed atSite actual stage0 stage1 recipient token0
    token1, others, by rw [recipient, toAddress_toU256], request.fork⟩

end

section
open Blanc.Lift.UniswapV4 PoolManager.GasModify PositionManager.GasCallback
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)
open Proof

/-- **What each actual removal site owes the two takes, from the transaction, with what the
removal keeps**: the `payments`
premise of `v4_withdrawn_of_sends`, from that theorem's own premises (`sends`, `run`, `behave`,
`minimaMet`, `joined`, `read`, `same`, `unsubscribed`) and the history's forks
(`forks`). The request the call carries opens a removal in what the call tried, so the minima
and the token limits are read off the headline's `MinimaMet` and `BelowLimit` there; the
currencies' code at `W` comes from their conduct (`BookReadsApart`, `Lp.call_code_of_now`); for
ether, the ether invariant where the call starts (`Lp.etherState_of_landing`) crosses the raising
of the two locks; and the site's own facts are `Lp.removalPaymentSite_of_books`. Beside them: every
account but the manager's is where the removal returns as where the callback calls it
(`Lp.OthersKept`), the TAKE_PAIR pays the ask's recipient, and the walks' rules hold at the site. -/
theorem Lp.removalPaymentSiteKept_of_execution {hist : History}
    {freshAt posmFreshAt readAt : Nat} {gasFigure : Lp.GasFigure} {M T0 : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {books : RuleBooks}
    (forks : UnderManagerForks hist)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask payDepth
      (PlainRecipient hist readAt landing ask.recipient))
    (minimaMet : MinimaMet held ask (attempt execution))
    (joined :
      let W := execution.running.state.world
      let S := Lp.landingSeeds landing execution W held.t
      let B := books.forCurrency1
      (landing.state.getCode manager = managerCode ∧ landing.state.getCode Posm.addr = Posm.code) ∧
      (Lp.poolKey W held.t = held.pool ∧ Lp.NoRemovalHook (Lp.poolKey W held.t) ∧
        Lp.ApprovedOrOwner W held.owner held.t ∧ ask.amount ≤ Lp.liquidity W held.t ∧
        Lp.WordsApart W held.t) ∧
      (B.token.addr ≠ manager ∧ B.token.addr ≠ Posm.addr) ∧
      (held.pool.currency0 ≠ 0 → held.pool.currency0 ≠ manager ∧ held.pool.currency0 ≠ Posm.addr) ∧
      held.pool.currency0.toU256.toNat < held.pool.currency1.toU256.toNat ∧
      ((∃ Gh, Proof.RelOn S W Gh) ∧ (∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S) ∧
        LockFactsOn S W ∧ Proof.PreApart (S ++ constantPres) ∧ Locked W ∧
        (B.token.balance W manager < 2 ^ 127 →
          (held.pool.currency0 ≠ 0 → books.forCurrency0.token.balance W manager < 2 ^ 127) →
          ∀ i : Fin 2, Lp.owed W held.t ask.amount i < 2 ^ 127)) ∧
      (deltaPre Posm.addr (Lp.poolKey W held.t).currency0 ∈ S ∧
        deltaPre Posm.addr (Lp.poolKey W held.t).currency1 ∈ S ∧
        bitmapPre (Lp.poolKey W held.t)
          (PoolManager.flipWordPos (PoolManager.intW (Lp.position W held.t).lo.val)
            (PoolManager.intW (Lp.poolKey W held.t).tickSpacing.val)).toInt ∈ S ∧
        bitmapPre (Lp.poolKey W held.t)
          (PoolManager.flipWordPos (PoolManager.intW (Lp.position W held.t).hi.val)
            (PoolManager.intW (Lp.poolKey W held.t).tickSpacing.val)).toInt ∈ S) ∧
      Proof.PreApart (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr] ++
        constantPres) ∧
      ∀ a, (∀ b ∈ B.token.reads ++ B.allowanceReads,
          manager ≠ b ∧ (Lp.callbackWorld W a).state.Protected b) ∧
        TokenState (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr]) B.token 0
          (Lp.callbackWorld W a) 0 ∧
        (∀ s, B.allowance (Lp.callbackWorld W a) manager s = 0) ∧
        ((Lp.callbackWorld W a).state.get B.token.addr).code.size ≠ 0 ∧
        Lp.FirstAt held.pool.currency0 books.forCurrency0
          (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr]) 0 0
          (Lp.callbackWorld W a))
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) execution.running.state.world)
    (unsubscribed : held.subscribed = false)
    (within : Lp.ModifyWithin execution.running.state.world held.owner held.t ask.amount M)
    (need : Lp.withdrawGasFloorAt M (Lp.pairNeed held.pool.currency0 T0 (ask.gas.forSide .token0)
      (ask.gas.forSide .token1)) ≤ gasFigure landing.block.fork landing.world held ask) :
    ∀ callback state site access after,
      Lp.NegativeRemovalSite execution.running.state.world execution.frame.message.context
        execution.running.state.machine.gasLeft held.t ask.amount ask.min0.val ask.min1.val
        ask.recipientWord callback state site access →
      Lp.ActualCallback ⟨0, execution.frame.message.context, execution.running.state⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld execution.running.state.world held.owner) site.state
          (Lp.valsWith execution.running.state.world held.owner held.t ask.amount ask.min0.val
            ask.min1.val) site.state.machine.gasLeft access)
        delta fees after charge) →
      Lp.RemovalPaymentSite (ownCall execution).made execution.running.state.world held.owner held.t
        ask.amount ask.min0.val ask.min1.val ask.recipient books.forCurrency0 books.forCurrency1
        (Lp.landingSeeds landing execution execution.running.state.world held.t) site access after ∧
        Lp.OthersKept manager (Lp.callbackWorld execution.running.state.world held.owner) after ∧
        (takePairRecipient site.context after (cw site.context 0x264)).toAddress = ask.recipient ∧
        WalkRules site.context.block.fork := by
  obtain ⟨⟨managerInPlace, posmInPlace⟩, ⟨pool, quiet, hside, hpart, apart⟩, _, _, ordered,
    ⟨⟨Gh, related⟩, positionListed, lockFacts, preApart, hlocked, owed⟩,
    ⟨tracked0, tracked1, _, _⟩, seedsApart, atCallback⟩ := joined
  have holds := (Lp.positionParts_of_same read sends.1 same).2.2.2.2
  have fresh : FreshAtBlockEnd hist freshAt := read.1.1.1
  have posmWarm := Lp.posm_warm_of_run posmInPlace sends run
  obtain ⟨_, fits, admits, owner, ⟨live, hdl⟩, fee, carries, covers⟩ := sends
  have paid : Lp.RecipientResolves (· = held.owner) ask.recipientWord ask.recipient := by
    refine ⟨fits.1, ?_⟩
    unfold Ask.recipientWord
    cases sender : ask.toSender
    · exact .inl rfl
    · exact .inr ⟨rfl, fits.2 sender⟩
  have request := requestOf_eq_withdrawalWith execution.running.state.world held ask pool unsubscribed
  -- Currency 1 is the book's token; its conduct; and currency 0's.
  have tokenSide := behave .token1
  have token : held.pool.currency1 = books.forCurrency1.token.addr := by
    by_cases ether : held.pool.currency1 = 0
    · rw [ether] at ordered
      exact absurd ordered (Nat.not_lt_zero _)
    · simp only [currencyOf, ether, ↓reduceIte, RuleBooks.forSide] at tokenSide
      exact tokenSide.1.symm
  have nonzero : currencyOf held.pool .token1 ≠ 0 := by
    change held.pool.currency1 ≠ 0
    rw [token]
    exact books.forCurrency1.token.addr_ne_zero
  simp only [nonzero, ↓reduceIte] at tokenSide
  obtain ⟨_, reads1, _, _, below1, _⟩ := tokenSide
  have side0 : held.pool.currency0 ≠ 0 →
      books.forCurrency0.token.addr = held.pool.currency0 ∧ BookReadsApart books.forCurrency0 hist ∧
        BelowLimit books.forCurrency0 (attempt execution) := by
    intro token0
    have side := behave .token0
    simp only [currencyOf, token0, ↓reduceIte, RuleBooks.forSide] at side
    exact ⟨side.1, side.2.1, side.2.2.2.2.1⟩
  -- The transaction's call.
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  have ran := run
  obtain ⟨prep, f, prepares, entry⟩ := run
  obtain ⟨kind, hrec, hcd, hcode, caller, hstatic, depth, block, _, gasLeft⟩ :=
    Lp.prepare_frame_of_carries noGas fee carries posmInPlace prepares
  obtain ⟨frameEq, entered, context, machine⟩ :=
    Lp.entered_of_prepares admits landing.gasLimit_lt prepares entry
  obtain ⟨hmgr, hposm, hlock, _⟩ :=
    Lp.entryWorld_of_prepares noGas fee carries managerInPlace posmInPlace prepares entry
  subst frameEq
  have hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey execution.running.state.world
      held.t).currency0 T0 (ask.gas.forSide .token0) (ask.gas.forSide .token1)) ≤
      execution.running.state.machine.gasLeft := by
    rw [pool, machine, gasLeft]
    exact need.trans covers
  have callerOwner : execution.frame.message.context.caller = held.owner := by rw [caller, owner]
  have hfork : execution.frame.message.context.block.fork ∈ managerForks := by
    rw [block]
    exact landing.fork_mem
  have facts := Lp.executionEntryFacts admits ran managerInPlace
  -- The currencies' code at `W`, and the words of the pool.
  have codeAt : ∀ {b : Address}, (hist.now.state.getCode b).size ≠ 0 →
      ¬ isValidDelegation (hist.now.state.getCode b) →
      (execution.running.state.world.state.getCode b).size ≠ 0 ∧
        getDelegatedCodeAddress (execution.running.state.world.state.getCode b) = none := by
    intro b size nd
    rw [Lp.call_code_of_now ran size nd rfl]
    refine ⟨size, ?_⟩
    unfold getDelegatedCodeAddress
    rw [ite_eq_right nd]
  have tokenApart := reads1 _ List.mem_cons_self
  have token1At := codeAt tokenApart.2.2.1 tokenApart.2.2.2
  have token0At : held.pool.currency0 ≠ 0 →
      (execution.running.state.world.state.getCode held.pool.currency0).size ≠ 0 ∧
        getDelegatedCodeAddress (execution.running.state.world.state.getCode held.pool.currency0) =
          none := by
    intro token0
    obtain ⟨addr0, reads0, -⟩ := side0 token0
    have apart0 := reads0 _ List.mem_cons_self
    rw [addr0] at apart0
    exact codeAt apart0.2.2.1 apart0.2.2.2
  have currency0 : Lp.currency execution.running.state.world held.t 0 = held.pool.currency0 := by
    unfold Lp.currency
    rw [ite_eq_left rfl, pool]
  have currency1 : Lp.currency execution.running.state.world held.t 1 = books.forCurrency1.token.addr := by
    unfold Lp.currency
    rw [ite_eq_right (by decide), pool, token]
  -- For ether, the ether invariant at the callback's world.
  have etherAt : ∀ a, held.pool.currency0 = 0 →
      EtherState (Lp.landingSeeds landing execution execution.running.state.world held.t ++
          [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr]) 0
        (Lp.callbackWorld execution.running.state.world a) 0 ∧
      totalEther (Lp.callbackWorld execution.running.state.world a).state < 2 ^ 256 := by
    intro a ether
    have firstIn : deltaPre Posm.addr held.pool.currency0 ∈
        Lp.landingSeeds landing execution execution.running.state.world held.t := by
      rw [← pool]
      exact tracked0
    have tokenIn : deltaPre Posm.addr books.forCurrency1.token.addr ∈
        Lp.landingSeeds landing execution execution.running.state.world held.t := by
      rw [← token, ← pool]
      exact tracked1
    have first := (atCallback a).2.2.2.2
    unfold Lp.FirstAt at first
    rw [ite_eq_left ether] at first
    refine ⟨((Lp.etherState_of_landing forks fresh admits ran behave ether preApart).callbackWorld a
      hlocked preApart).congr fun x => ⟨fun member => List.mem_append_left _ member, fun member => ?_⟩,
      first⟩
    rcases List.mem_append.mp member with member | member
    · exact member
    · rcases List.mem_cons.mp member with rfl | member
      · exact firstIn
      · rcases List.mem_singleton.mp member with rfl
        exact tokenIn
  -- The removal the request opens in what the call tried: the minima, and what is owed fits.
  obtain ⟨frame, running, ent⟩ := execution
  obtain ⟨pc, c, st⟩ := running
  obtain rfl : pc = 0 := entered.pc
  dsimp only at context
  subst context
  have hfresh : Sh st.world st [] Memory.empty st.machine.gasLeft 0 :=
    ⟨entered.stack, entered.memory, (Nat.sub_zero _).symm, Nat.zero_le _, rfl⟩
  have hG : st.machine.gasLeft + 351900 < 2 ^ 256 := by
    have := entered.gasLeft_lt
    dsimp only at this
    omega
  have hg : 32744 ≤ st.machine.gasLeft := le_trans (by decide) (within.floor_bounds hgas).1
  have opens := (Lp.withdrawalUntil_tried_opensThen (min0 := ask.min0.val) (min1 := ask.min1.val)
    (fun _ _ => True) st.world held.t ask.amount ask.recipientWord ask.deadline hcode hfork
    (hcd.trans request) (by rw [block]; exact live) hdl hstatic (by rw [depth]; decide) hrec hlock hlocked
    hmgr hposm (by rw [callerOwner]; exact hside) hpart hfresh posmWarm hg (by omega) (by intros; trivial)
    (Frame.Run.canonical _)).opens
  have ours : Lp.Ours (ownCall ⟨frame, ⟨0, frame.message.context, st⟩, ent⟩).made.call.message.context :=
    .inr ⟨hrec, hcode⟩
  obtain ⟨removal, mem, startAt⟩ := Lp.removal_mem_liquidityCallsIn ours opens
  have minima := minima_of_minimaMet minimaMet mem startAt
  have owedFits := owed (Lp.balance_lt_of_belowLimit ours opens below1)
    fun token0 => Lp.balance_lt_of_belowLimit ours opens (side0 token0).2.2
  -- The site.
  rw [← callerOwner] at within
  rw [← callerOwner]
  intro callback state site access after atSite actual receipt
  exact Lp.removalPaymentSite_of_books facts (fun _ member => member) (Lp.landingSeeds_hashed landing _ _ _)
    hfork hmgr hposm quiet holds hpart minima within hgas related positionListed owedFits lockFacts hlocked
    preApart tracked0 tracked1 apart (paid.mono fun sender => sender.trans callerOwner.symm) currency0
    currency1 (fun token0 => (side0 token0).1) seedsApart token1At.1 token1At.2 (fun token0 => (token0At token0).1)
    (fun token0 => (token0At token0).2) (etherAt _) atSite actual receipt

/-- **What each actual removal site owes the two takes, from the transaction**: the `payments`
premise of `v4_withdrawn_of_sends`, from that theorem's own premises (`sends`, `run`, `behave`,
`minimaMet`, `joined`, `read`, `same`, `unsubscribed`) and the history's forks
(`forks`). The request the call carries opens a removal in what the call tried, so the minima
and the token limits are read off the headline's `MinimaMet` and `BelowLimit` there; the
currencies' code at `W` comes from their conduct (`BookReadsApart`, `Lp.call_code_of_now`); for
ether, the ether invariant where the call starts (`Lp.etherState_of_landing`) crosses the raising
of the two locks; and the site's own facts are `Lp.removalPaymentSite_of_books`. -/
theorem Lp.removalPaymentSite_of_execution {hist : History}
    {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {books : RuleBooks}
    (forks : UnderManagerForks hist)
    (sends : SendsAs Lp.uniformFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask payDepth
      (PlainRecipient hist readAt landing ask.recipient))
    (minimaMet : MinimaMet held ask (attempt execution))
    (joined :
      let W := execution.running.state.world
      let S := Lp.landingSeeds landing execution W held.t
      let B := books.forCurrency1
      (landing.state.getCode manager = managerCode ∧ landing.state.getCode Posm.addr = Posm.code) ∧
      (Lp.poolKey W held.t = held.pool ∧ Lp.NoRemovalHook (Lp.poolKey W held.t) ∧
        Lp.ApprovedOrOwner W held.owner held.t ∧ ask.amount ≤ Lp.liquidity W held.t ∧
        Lp.WordsApart W held.t) ∧
      (B.token.addr ≠ manager ∧ B.token.addr ≠ Posm.addr) ∧
      (held.pool.currency0 ≠ 0 → held.pool.currency0 ≠ manager ∧ held.pool.currency0 ≠ Posm.addr) ∧
      held.pool.currency0.toU256.toNat < held.pool.currency1.toU256.toNat ∧
      ((∃ Gh, Proof.RelOn S W Gh) ∧ (∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S) ∧
        LockFactsOn S W ∧ Proof.PreApart (S ++ constantPres) ∧ Locked W ∧
        (B.token.balance W manager < 2 ^ 127 →
          (held.pool.currency0 ≠ 0 → books.forCurrency0.token.balance W manager < 2 ^ 127) →
          ∀ i : Fin 2, Lp.owed W held.t ask.amount i < 2 ^ 127)) ∧
      (deltaPre Posm.addr (Lp.poolKey W held.t).currency0 ∈ S ∧
        deltaPre Posm.addr (Lp.poolKey W held.t).currency1 ∈ S ∧
        bitmapPre (Lp.poolKey W held.t)
          (PoolManager.flipWordPos (PoolManager.intW (Lp.position W held.t).lo.val)
            (PoolManager.intW (Lp.poolKey W held.t).tickSpacing.val)).toInt ∈ S ∧
        bitmapPre (Lp.poolKey W held.t)
          (PoolManager.flipWordPos (PoolManager.intW (Lp.position W held.t).hi.val)
            (PoolManager.intW (Lp.poolKey W held.t).tickSpacing.val)).toInt ∈ S) ∧
      Proof.PreApart (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr] ++
        constantPres) ∧
      ∀ a, (∀ b ∈ B.token.reads ++ B.allowanceReads,
          manager ≠ b ∧ (Lp.callbackWorld W a).state.Protected b) ∧
        TokenState (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr]) B.token 0
          (Lp.callbackWorld W a) 0 ∧
        (∀ s, B.allowance (Lp.callbackWorld W a) manager s = 0) ∧
        ((Lp.callbackWorld W a).state.get B.token.addr).code.size ≠ 0 ∧
        Lp.FirstAt held.pool.currency0 books.forCurrency0
          (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr]) 0 0
          (Lp.callbackWorld W a))
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) execution.running.state.world)
    (unsubscribed : held.subscribed = false) :
    ∀ callback state site access after,
      Lp.NegativeRemovalSite execution.running.state.world execution.frame.message.context
        execution.running.state.machine.gasLeft held.t ask.amount ask.min0.val ask.min1.val
        ask.recipientWord callback state site access →
      Lp.ActualCallback ⟨0, execution.frame.message.context, execution.running.state⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld execution.running.state.world held.owner) site.state
          (Lp.valsWith execution.running.state.world held.owner held.t ask.amount ask.min0.val
            ask.min1.val) site.state.machine.gasLeft access)
        delta fees after charge) →
      Lp.RemovalPaymentSite (ownCall execution).made execution.running.state.world held.owner held.t
        ask.amount ask.min0.val ask.min1.val ask.recipient books.forCurrency0 books.forCurrency1
        (Lp.landingSeeds landing execution execution.running.state.world held.t) site access after := by
  intro callback state site access after atSite actual receipt
  exact (Lp.removalPaymentSiteKept_of_execution forks sends run behave minimaMet joined read same
    unsubscribed (Lp.modifyWithin_max _ _ _ _) (Lp.uniformFigure_floor _ _ _ _ 36600 unsubscribed) callback state site access after atSite actual receipt).1

end

end Blanc.V4

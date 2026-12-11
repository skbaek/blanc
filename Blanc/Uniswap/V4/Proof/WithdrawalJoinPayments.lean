import Blanc.Uniswap.V4.Proof.WithdrawalJoinSites
import Blanc.Uniswap.V4.Proof.WithdrawalReachedChild
import Blanc.Chain.FrameInProgress
import Blanc.Uniswap.V4.Proof.WithdrawalJoinBooks
import Blanc.Uniswap.V4.Proof.IntegrityManagerSpan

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
    (recipient : (takePairRecipient site.context after (cw site.context 0x264)).toAddress = r)
    (token0 : (cw site.context 0x224).and addrMask ≠ 0 →
      (cw site.context 0x224).toAddress = B0.token.addr)
    (token1 : (cw site.context 0x244).toAddress = B.token.addr) :
    Lp.RemovalPaymentSite root W ctx.caller t x min0 min1 r B0 B seeds site access after := by
  obtain ⟨rec, code, _, _, _, _, _, _, _, _, _, _, ⟨walk⟩, _, _, _, _, _, spawned⟩ := atSite
  obtain ⟨_, cbRun, cbFacts, cbScope⟩ := actual.scope facts scope (.inr ⟨rec, code⟩)
  exact ⟨(Frame.Run.Prefix.gasMeasure_le walk).trans_lt cbFacts.entered.gas,
    ⟨.inl rfl, Lp.spawn_tracked cbFacts cbScope hashed walk spawned⟩, stage0, stage1,
    Lp.EtherTokenPaymentSites.of_reached
      (Lp.etherTokenReachedSites_of_scope cbFacts cbScope hashed walk 0x280 after)
      recipient token0 token1⟩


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
    (takePairRecipient site.context after (cw site.context 0x264)).toAddress = r := by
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
  rw [withdrawalCallback_takeRecipient packet (paid.mono fun named => named ▸ lockAt),
    toAddress_toU256]

end

end Blanc.V4

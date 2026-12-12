import Blanc.Composition.Uniswap.V4.Proof.RulesOverMoves
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalSubscribedKept
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinNotified
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinPayments

/-!
# The books where a subscribed withdrawal's removal starts

A subscribed position's withdrawal is the position manager's
`multicall([unsubscribe(t), removal])`. Its removal starts in the world `W1` that the first leg,
`unsubscribe(t)`, left: the actual run of the bundle up to its second `DELEGATECALL` is a prefix `P`
of the transaction's call (`Lp.FirstLeg`). This module gives the token's rules along `P` and the
books at `W1`:

* `Lp.firstLeg_rulesOver`: the token, and currency 0 when it is a token, keep the rules from where
  the transaction lands along what `P` did to `W1` (`RulesOver.of_prefix`). The position manager's
  frames along `P` make three kinds of call: `unsubscribe(t)` itself, the manager's lock query
  (`LockQuery`) and the subscriber's notification (`NotifyMade`). A call to outside code keeps the
  rules over itself as `KeepsRulesInside` gives for what the transaction tried
  (`Lp.ownCalls_did_prefix`: what was kept along a prefix is among what was tried); the read
  accounts keep their code throughout (`code_tried_calls`).
* `Lp.joinBooks_at_notified`: the books at `W1`, by `Lp.joinBooks_at_reached` at the second
  `DELEGATECALL`, with the position at `W1` as read given by `same` and `positionKept` (the
  position's key and range at `W1` are those where the call's code started). `positionKept` is
  derived in `WithdrawalSubscribedPosition.lean` (`Lp.positionKept_firstLeg`).
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4 Headline Proof
open PositionManager.GasUnsubscribe (LockQuery NotifyMade UnsubscribeCalls notifyMade_quiet
  notify_packet)

/-! ### Generic facts about runs -/

/-- **Code persists along a run, to where it stops and after each call it made**: an account's
nonempty code where a run starts is its code where a prefix stops and in the world after each call
the run tried at its own level, for a run that does not end taking a call's reply. -/
theorem code_tried_calls {a : Address} {code : ByteArray} (hsize : code.size ≠ 0)
    {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
    (hc : r.state.world.state.getCode a = code)
    (hfin : ∀ out, e = .exit out → Frame.rawFinished out = true) :
    (∀ s, e = .at s → s.state.world.state.getCode a = code) ∧
      ∀ m i w, Item.call m i w ∈ calls (tried t) → w.state.getCode a = code := by
  have hcs : (r.state.world.state.get a).code.size ≠ 0 := by
    change (r.state.world.state.getCode a).size ≠ 0
    rw [hc]
    exact hsize
  induction t with
  | stop r =>
    refine ⟨fun s h => by cases h; exact hc, fun m i w h => ?_⟩
    simp only [tried, calls, List.not_mem_nil] at h
  | halt hs =>
    refine ⟨fun s h => (by cases h), fun m i w h => ?_⟩
    simp only [tried, calls, List.not_mem_nil] at h
  | @next r pc state e hs rest ih =>
    have hc' : state.world.state.getCode a = code := (step_code hcs hs).trans hc
    obtain ⟨atEnd, inCalls⟩ := ih hc' hfin (by
      change (state.world.state.getCode a).size ≠ 0
      rw [hc']
      exact hsize)
    refine ⟨atEnd, fun m i w h => ?_⟩
    simp only [tried, calls] at h
    exact inCalls m i w h
  | @callDone r f pending pc res state e hs hen hres rest ih =>
    have hc' : state.world.state.getCode a = code := spawn_resume_done_code hsize hc hs hen hres
    obtain ⟨atEnd, inCalls⟩ := ih hc' hfin (by
      change (state.world.state.getCode a).size ≠ 0
      rw [hc']
      exact hsize)
    refine ⟨atEnd, fun m i w h => ?_⟩
    simp only [tried, calls] at h
    rcases List.mem_cons.mp h with h | h
    · cases h
      exact hc'
    · exact inCalls m i w h
  | @callRan r f pending pc cr raw state e hs hen child hres rest ihChild ihRest =>
    have hcr : cr.state.world.state.getCode a = code :=
      ((enter_code hs hcs).1 cr hen).trans hc
    have hc' : state.world.state.getCode a = code :=
      spawn_resume_ran_code hsize hc hs (spine_keep_code child hsize hcr).2 hres
    obtain ⟨atEnd, inCalls⟩ := ihRest hc' hfin (by
      change (state.world.state.getCode a).size ≠ 0
      rw [hc']
      exact hsize)
    refine ⟨atEnd, fun m i w h => ?_⟩
    simp only [tried, calls] at h
    rcases List.mem_cons.mp h with h | h
    · cases h
      exact hc'
    · exact inCalls m i w h
  | callDoneEnd hs hen hres =>
    have ended := hfin _ rfl
    rw [resumeCaller_error_raw hres] at ended
    cases ended
  | callRanEnd hs hen child hres =>
    have ended := hfin _ rfl
    rw [resumeCaller_error_raw hres] at ended
    cases ended

/-- **A call the two contracts made, in what was kept of a list whose calls into them make no
call, is one of the list's own calls**, with the same call and world after. -/
theorem callsAmong_ownCalls_keeping_quiet : ∀ (L : List Item),
    (∀ m i a, Item.call m i a ∈ L → Lp.Ours m.message.context → CallsAre (calls i) []) →
    ∀ c ∈ callsAmong (ownCalls (keeping (fun _ => False) L)), ∃ i, Item.call c.call i c.after ∈ L
  | [], _, c, h => by rw [keeping, ownCalls] at h; cases h
  | .step b :: rest, quiet, c, h => by
    rw [keeping, callsAmong_ownCalls_step] at h
    obtain ⟨i, m⟩ := callsAmong_ownCalls_keeping_quiet rest
      (fun m i a mem => quiet m i a (List.mem_cons_of_mem _ mem)) c h
    exact ⟨i, List.mem_cons_of_mem _ m⟩
  | .call made inside after :: rest, quiet, c, h => by
    classical
    rw [keeping, callsAmong_ownCalls_call] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨inside, List.mem_cons_self⟩
    rcases List.mem_append.mp h with h | h
    · by_cases ours : Lp.Ours made.message.context
      · rw [ite_eq_left ours, ite_eq_right (fun f => f)] at h
        have free := quiet made inside after List.mem_cons_self ours
        split at h
        · rw [ownCalls_keeping_of_noCalls _ free] at h
          cases h
        · rw [ownCalls] at h
          cases h
      · rw [ite_eq_right ours] at h
        cases h
    · obtain ⟨i, m⟩ := callsAmong_ownCalls_keeping_quiet rest
        (fun m i a mem => quiet m i a (List.mem_cons_of_mem _ mem)) c h
      exact ⟨i, List.mem_cons_of_mem _ m⟩
termination_by L => sizeOf L

/-- **What a frame did along a prefix of a call's run is among what the call tried**: each call the
two contracts made along a prefix `P` of the run `R` of the code of a call `root` of the two
contracts is one they made in `root.attempt`, with the same call and world after, and, for a call
to outside code, the same list inside. -/
theorem Lp.ownCalls_did_prefix {r m : Frame.Running} {e : Except Fault Frame.Exit}
    (R : Frame.Run r (.exit e)) {root : CallMade} (rinside : root.inside = tried R)
    (P : Frame.Run.Prefix r m) (ours : Lp.Ours root.call.message.context) :
    ∀ c ∈ callsAmong (ownCalls (did P)),
      ∃ c' ∈ callsAmong (ownCalls [root.attempt]), c'.call = c.call ∧ c'.after = c.after ∧
        (¬ Lp.Ours c.call.message.context → c'.inside = c.inside) := by
  intro c member
  rw [← keeping_never_tried P (fun out h => by cases h)] at member
  obtain ⟨c', mem', same⟩ := callsAmong_ownCalls_keeping_ours (tried P) c member
  refine ⟨c', ?_, same⟩
  have hm : Frame.run m = e :=
    (Frame.Run.run_eq_of_prefix P).symm.trans ((Frame.run_iff _ _).mp ⟨R⟩)
  obtain ⟨u⟩ : Nonempty (Frame.Run m (.exit e)) := (Frame.run_iff m _).mpr hm
  have triedEq : tried R = tried P ++ tried u := by
    rw [Subsingleton.elim R (Frame.Run.append P u), CallView.tried_append]
  change c' ∈ callsAmong (ownCalls [Item.call root.call (keeping Lp.Ours root.inside) root.after])
  rw [callsAmong_ownCalls_call, ite_eq_left ours, rinside, triedEq, keeping_append, ownCalls_append']
  refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
  rw [callsAmong, List.filterMap_append]
  exact List.mem_append_left _ mem'

/-! ### The token's rules along the first leg -/

/-- **The token's rules along the bundle's first leg**, for any rule book: along what the actual
prefix `P` of the bundle's frame did, from `start` to the world `st2` where the second
`DELEGATECALL` is reached. From the rules to the frame's first world (`toStart`), the token and
the read accounts none of the two contracts, the read accounts holding code where the frame
starts, and the rules over each call to outside code the two contracts' frames made along `P`
(`outside`). The frame and `unsubscribe(t)`'s run the position manager; their calls are
`unsubscribe(t)` itself, the lock query and the notification (`UnsubscribeCalls`); a notification
running either contract's code makes no call (`notifyMade_quiet`); outside code leaves the read
accounts their code (`code_tried_calls`); rules 4 and 7 ask nothing of a call into either
contract. -/
theorem Lp.firstLeg_rulesOver_of (B : RuleBook)
    (tokOut : B.token.addr ≠ manager ∧ B.token.addr ≠ Posm.addr)
    (accOut : ∀ a ∈ B.readAccounts, a ≠ manager ∧ a ≠ Posm.addr)
    {ctx : CallContext} {s st2 : Frame.State} {v : PositionManager.GasUnsubscribe.Vals}
    {P : Frame.Run.Prefix ⟨0, ctx, s⟩ ⟨0x1be1, ctx, st2⟩} (leg : Lp.FirstLeg ctx s v st2 P)
    (ours : Lp.Ours ctx) (hfork : ctx.block.fork ∈ managerForks)
    (coded : ∀ a ∈ B.readAccounts, (s.world.state.getCode a).size ≠ 0)
    {start : World} (toStart : RulesOver B start [] s.world)
    (outside : ∀ c ∈ callsAmong (ownCalls (did P)), ¬ Lp.Ours c.call.message.context →
      RulesOver B c.call.start [.call c.call c.inside c.after] c.after) :
    RulesOver B start (did P) st2.world := by
  obtain ⟨st1, p1, f1, pend1, pc1, cr1, out1, rs1, spawn1, ent1, run1, hr1, p12, hP, free1, free12,
    crctx, kind1, -, rec1, code1, -, -, calls1, -, -, -⟩ := leg
  have prot : ProtOn B.readAccounts s.world := fun a m => Or.inr (coded a m)
  refine RulesOver.of_prefix B tokOut accOut P ours prot toStart fun c member => ?_
  by_cases cOurs : Lp.Ours c.call.message.context
  · -- A call into either contract: not to a read account, and neither a transfer nor a balance
    -- query of the token.
    have notTok : c.call.message.context.recipient ≠ B.token.addr := by
      rcases cOurs with ⟨rec, _⟩ | ⟨rec, _⟩
      · rw [rec]; exact fun h => tokOut.1 h.symm
      · rw [rec]; exact fun h => tokOut.2 h.symm
    refine ⟨⟨.inr fun a m same => ?_, fun no => (no cOurs).elim⟩, fun amount h => ?_, fun q => ?_⟩
    · rcases cOurs with ⟨rec, _⟩ | ⟨rec, _⟩
      · exact (accOut a m).1 (same.symm.trans rec)
      · exact (accOut a m).2 (same.symm.trans rec)
    · exfalso
      unfold transferBy? at h
      split at h
      · split at h
        · exact notTok (by assumption : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _).2.2.2.1
        · cases h
      · cases h
    · obtain ⟨_, _, _, _, toTok, _⟩ := q
      exact (notTok toTok).elim
  · -- A call to outside code: one `unsubscribe(t)`'s frame made at its own level.
    have rules := outside c member cOurs
    have head : Item.call c.call c.inside c.after ∈ everywhere [Item.call c.call c.inside c.after] := by
      rw [everywhere]
      exact List.mem_cons_self
    have blk : f1.message.context.block = ctx.block := by
      obtain ⟨_, hm⟩ := step_spawn_message spawn1
      exact (MessageOp.step_spawn_context hm).1
    have plain : ∀ a, (a = manager ∨ a = Posm.addr) →
        ¬ f1.message.context.block.rules.isPrecompile a := by
      intro a h
      rw [blk]
      rcases h with rfl | rfl
      · exact (forks_notPrecompile _ hfork).1
      · exact (forks_notPrecompile _ hfork).2
    -- Each call `unsubscribe(t)`'s frame made is the lock query or the notification.
    have row : ∀ m i a, Item.call m i a ∈ tried run1 →
        LockQuery f1.message.context m i ∨ NotifyMade f1.message.context v m i := by
      intro m i a mem
      have seen := mem_calls_of_mem mem
      rcases calls1 with both | lock
      · obtain ⟨r, inRows, holds⟩ := CallView.CallsAre.row_of_mem both seen
        rcases List.mem_cons.mp inRows with rfl | inRows
        · exact .inl holds
        · rw [List.mem_singleton] at inRows
          subst inRows
          exact .inr holds
      · obtain ⟨r, inRows, holds⟩ := CallView.CallsAre.row_of_mem lock seen
        rw [List.mem_singleton] at inRows
        subst inRows
        exact .inl holds
    have quiet : ∀ m i a, Item.call m i a ∈ tried run1 → Lp.Ours m.message.context →
        CallsAre (calls i) [] := by
      intro m i a mem mOurs
      rcases row m i a mem with lq | n
      · exact lq.2.2.2.2
      · obtain ⟨s', m1, grant, access, callerEq, msg, item⟩ := n
        have recipient : m.message.context.recipient = v.subWord.toAddress := by
          rw [msg]
          rfl
        have code : m.message.context.code = PositionManager.code ∨
            m.message.context.code = PoolManager.code := by
          rcases mOurs with ⟨_, c⟩ | ⟨_, c⟩
          · exact .inr (c.trans PoolManager.code_eq_managerCode.symm)
          · exact .inl c
        have npre : ¬ f1.message.context.block.rules.isPrecompile v.subWord.toAddress := by
          rw [← recipient]
          rcases mOurs with ⟨mm, _⟩ | ⟨pp, _⟩
          · exact plain _ (.inl mm)
          · exact plain _ (.inr pp)
        exact notifyMade_quiet ⟨s', m1, grant, access, callerEq, msg, item⟩ npre code
    -- `c` is among the calls of `unsubscribe(t)`'s frame.
    have unsubOurs : Lp.Ours f1.message.context := .inr ⟨rec1, code1⟩
    have inUnsub : c ∈ callsAmong (ownCalls (keeping (fun _ => False) (tried run1))) := by
      have hdid : did P = keeping (fun _ => False) (tried P) :=
        (keeping_never_tried P (fun out h => by cases h)).symm
      rw [hdid, hP, CallView.tried_append, keeping_append, ownCalls_append', callsAmong,
        List.filterMap_append, ← callsAmong, ← callsAmong,
        ownCalls_keeping_of_noCalls _ (by rw [calls_tried_callFree p1 free1]; trivial)] at member
      rw [tried, keeping, keeping, callsAmong_ownCalls_step, callsAmong_ownCalls_call,
        ownCalls_keeping_of_noCalls _ (by rw [calls_tried_callFree p12 free12]; trivial)] at member
      simp only [callsAmong, List.filterMap_nil, List.append_nil, List.nil_append] at member
      rcases List.mem_cons.mp member with rfl | member
      · exact (cOurs unsubOurs).elim
      rw [ite_eq_left unsubOurs, ite_eq_right (fun f => f)] at member
      split at member
      · exact member
      · rw [ownCalls] at member
        cases member
    obtain ⟨i, hi⟩ := callsAmong_ownCalls_keeping_quiet (tried run1) quiet c inUnsub
    refine ⟨⟨?_, fun _ => ⟨rules, fun a m => ?_⟩⟩, rules.transferMost _ _ _ head,
      rules.balanceTrue _ _ _ head⟩
    · rcases row c.call i c.after hi with lq | n
      · exact .inr fun a m same =>
          (accOut a m).1 (same.symm.trans (lq.2.2.1.trans managerWord_toAddress))
      · obtain ⟨_, _, _, _, _, msg, _⟩ := n
        exact .inl (by rw [msg]; rfl)
    · have at1 := (code_tried_calls (coded a m) p1 rfl (fun _ h => by cases h)).1 _ rfl
      have atCr : cr1.state.world.state.getCode a = s.world.state.getCode a :=
        ((enter_code spawn1 (by
          change (st1.world.state.getCode a).size ≠ 0
          rw [at1]
          exact coded a m)).1 cr1 ent1).trans at1
      have after := (code_tried_calls (coded a m) run1 atCr (fun out h => by cases h; rfl)).2
        c.call i c.after (mem_calls_of_mem hi)
      refine Or.inr ?_
      change (c.after.state.getCode a).size ≠ 0
      rw [after]
      exact coded a m

/-- **A token's rules along the bundle's first leg, from its conduct**: for a token that behaves
as the withdrawal's premises ask of it (`TokenBehaves`), with the transaction's call the bundle's
frame of the position manager (`Lp.Ours`, under one of the manager's forks), the token keeps the
rules from where the transaction lands along what the actual prefix `P` to the second
`DELEGATECALL` did, to the world `st2` there. `BookReadsApart` gives the token and its read
accounts apart from the two contracts and holding code; the third part of `KeepsRulesToCall` the
rules to the call's first world; `KeepsRulesInside` the rules over each call to outside code, as
the call tried it (`Lp.ownCalls_did_prefix`). -/
theorem Lp.firstLeg_rulesOver_of_behaves {hist : History} {freshAt : Nat}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} (B : RuleBook) {r : Address} {gas depth : Nat}
    (behaves : TokenBehaves B hist freshAt landing (ownCall execution) r gas depth)
    (run : IsRunAs landing tx admitted execution)
    {s st2 : Frame.State} {v : PositionManager.GasUnsubscribe.Vals}
    (hrun : execution.running = ⟨0, execution.frame.message.context, s⟩)
    (ours : Lp.Ours execution.frame.message.context)
    (hfork : execution.frame.message.context.block.fork ∈ managerForks)
    {P : Frame.Run.Prefix ⟨0, execution.frame.message.context, s⟩
      ⟨0x1be1, execution.frame.message.context, st2⟩}
    (leg : Lp.FirstLeg execution.frame.message.context s v st2 P) :
    RulesOver B landing.world (did P) st2.world := by
  obtain ⟨reads, ⟨-, -, toStart⟩, inside, -, -⟩ := behaves
  rw [(ownCall execution).made.forRules_of_ours ours] at inside
  have coded : ∀ a ∈ B.readAccounts, (s.world.state.getCode a).size ≠ 0 := by
    intro a m
    obtain ⟨-, -, size, nd⟩ := reads a (List.mem_cons_of_mem _ m)
    have now := Lp.call_code_of_now run size nd rfl
    rw [hrun] at now
    change (s.world.state.getCode a).size ≠ 0
    rw [now]
    exact size
  have toStart' : RulesOver B landing.world [] s.world := by
    have h : RulesOver B landing.world [] execution.running.state.world := toStart
    rw [hrun] at h
    exact h
  obtain ⟨frame, running, ent⟩ := execution
  dsimp only at hrun
  subst hrun
  refine Lp.firstLeg_rulesOver_of B ⟨(reads _ List.mem_cons_self).1, (reads _ List.mem_cons_self).2.1⟩
    (fun a m => ⟨(reads a (List.mem_cons_of_mem _ m)).1, (reads a (List.mem_cons_of_mem _ m)).2.1⟩)
    leg ours hfork coded toStart' fun c member cOurs => ?_
  obtain ⟨c', mem', hcall, hafter, hin⟩ := Lp.ownCalls_did_prefix (root := (ownCall ⟨frame, ⟨0, frame.message.context, s⟩, ent⟩).made)
    (⟨frame, ⟨0, frame.message.context, s⟩, ent⟩ : TopLevel.Execution).run rfl P ours c member
  have rules := inside c' (by rw [contractCalls_eq]; exact mem') (by rw [hcall]; exact cOurs)
  rw [hcall, hafter, hin cOurs] at rules
  exact rules

/-- **The token, and currency 0 when it is a token, keep the rules along the bundle's first
leg**, from where the transaction lands to the world `st2` where the second `DELEGATECALL` is
reached, along what the actual prefix `P` did: from the headline's `run` and `behave`, currency 1
the book's token (`token`), and the transaction's call the bundle's frame of the position manager
under one of the manager's forks. -/
theorem Lp.firstLeg_rulesOver {hist : History} {freshAt : Nat}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {books : RuleBooks} {held : Holding} {ask : Ask}
    {depth : Nat} {plain : Prop}
    (run : IsRunAs landing tx admitted execution)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask depth plain)
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    {s st2 : Frame.State} {v : PositionManager.GasUnsubscribe.Vals}
    (hrun : execution.running = ⟨0, execution.frame.message.context, s⟩)
    (ours : Lp.Ours execution.frame.message.context)
    (hfork : execution.frame.message.context.block.fork ∈ managerForks)
    {P : Frame.Run.Prefix ⟨0, execution.frame.message.context, s⟩
      ⟨0x1be1, execution.frame.message.context, st2⟩}
    (leg : Lp.FirstLeg execution.frame.message.context s v st2 P) :
    RulesOver books.forCurrency1 landing.world (did P) st2.world ∧
      (held.pool.currency0 ≠ 0 → RulesOver books.forCurrency0 landing.world (did P) st2.world) := by
  have tokenSide := behave .token1
  have tokenNonzero : held.pool.currency1 ≠ 0 := by
    rw [token]; exact books.forCurrency1.token.addr_ne_zero
  simp only [currencyOf, tokenNonzero, ↓reduceIte, RuleBooks.forSide] at tokenSide
  refine ⟨Lp.firstLeg_rulesOver_of_behaves _ tokenSide.2 run hrun ours hfork leg, fun token0 => ?_⟩
  have side := behave .token0
  simp only [currencyOf, token0, ↓reduceIte, RuleBooks.forSide] at side
  exact Lp.firstLeg_rulesOver_of_behaves _ side.2 run hrun ours hfork leg

/-! ### The books at the second leg's start -/

/-- `Lp.joinBooks_at_notified`, with the ether invariant at `st2` when currency 0 is ether
(`Lp.joinBooks_at_reached_ether`). -/
theorem Lp.joinBooks_at_notified_ether {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {books : RuleBooks}
    {gasFigure : Lp.GasFigure} {depth : Nat} {plain : Prop}
    (forks : UnderManagerForks hist)
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask depth plain)
    (certain : CertainThroughout hist readAt landing execution held)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) execution.running.state.world)
    {s st2 : Frame.State} {v : PositionManager.GasUnsubscribe.Vals}
    (hrun : execution.running = ⟨0, execution.frame.message.context, s⟩)
    (posm : Lp.RunsPosm execution.frame.message.context)
    (hfork : execution.frame.message.context.block.fork ∈ managerForks)
    {P : Frame.Run.Prefix ⟨0, execution.frame.message.context, s⟩
      ⟨0x1be1, execution.frame.message.context, st2⟩}
    (leg : Lp.FirstLeg execution.frame.message.context s v st2 P)
    (positionKept : Lp.position st2.world held.t = Lp.position execution.running.state.world held.t) :
    let W := st2.world
    let S := Lp.landingSeeds landing execution W held.t
    (held.pool.currency0 = 0 → EtherState S 0 W 0) ∧
    Lp.poolKey W held.t = held.pool ∧ (∃ Gh, RelOn S W Gh) ∧
      (∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S) ∧ LockFactsOn S W ∧
      PreApart (S ++ constantPres) ∧ Locked W ∧
      (0 < Lp.liquidity W held.t → held.pool.currency0.toU256.toNat < held.pool.currency1.toU256.toNat) ∧
      (books.forCurrency1.token.balance W manager < 2 ^ 127 →
        (held.pool.currency0 ≠ 0 → books.forCurrency0.token.balance W manager < 2 ^ 127) →
        0 < Lp.liquidity W held.t →
        ∀ x ≤ Lp.liquidity W held.t, ∀ i : Fin 2, Lp.owed W held.t x i < 2 ^ 127) ∧
      ∀ a, TokenState S books.forCurrency1.token 0 (Lp.callbackWorld W a) 0 ∧
        (∀ s, books.forCurrency1.allowance (Lp.callbackWorld W a) manager s = 0) ∧
        if held.pool.currency0 = 0 then totalEther (Lp.callbackWorld W a).state < 2 ^ 127
        else TokenState S books.forCurrency0.token 0 (Lp.callbackWorld W a) 0 ∧
          ∀ s, books.forCurrency0.allowance (Lp.callbackWorld W a) manager s = 0 := by
  intro W S
  have token : held.pool.currency1 = books.forCurrency1.token.addr := by
    have side := behave .token1
    by_cases ether : held.pool.currency1 = 0
    · simp only [currencyOf, ether, ↓reduceIte] at side
      have ordered := Lp.currencies_ordered_of_read forks read side.1.1 certain.2
      rw [ether] at ordered
      exact absurd ordered (Nat.not_lt_zero _)
    · simp only [currencyOf, ether, ↓reduceIte, RuleBooks.forSide] at side
      exact side.1.symm
  have ours : Lp.Ours execution.frame.message.context := .inr posm
  obtain ⟨rules1, rules0⟩ := Lp.firstLeg_rulesOver run behave token hrun ours hfork leg
  have asRead : ∀ inHist : readAt < hist.runs.length,
      Lp.position st2.world held.t = Lp.position (stateWorld hist.runs[readAt].post.state) held.t :=
    fun inHist => positionKept.trans (same inHist).2.1
  obtain ⟨⟨⟨fresh, -⟩, -, -⟩, heldAt, -, -⟩ := read
  obtain ⟨-, -, admits, -⟩ := sends
  have apart := certain.2
  -- The place, reached outside the manager, and what stood before it.
  obtain ⟨frame, running, ent⟩ := execution
  dsimp only at hrun
  subst hrun
  let ex : TopLevel.Execution := ⟨frame, ⟨0, frame.message.context, s⟩, ent⟩
  have hm : Frame.run ⟨0x1be1, frame.message.context, st2⟩ = ex.outcome :=
    (Frame.Run.run_eq_of_prefix P).symm.trans ((Frame.run_iff _ _).mp ⟨ex.run⟩)
  obtain ⟨u⟩ : Nonempty (Frame.Run ⟨0x1be1, frame.message.context, st2⟩ (.exit ex.outcome)) :=
    (Frame.run_iff _ _).mpr hm
  have split : ex.run = Frame.Run.append P u := Subsingleton.elim _ _
  have reached := reachedOutside_append (a := manager)
    (show frame.message.context.recipient ≠ manager by rw [posm.1]; decide +kernel) P u
  rw [← split] at reached
  have inAttempt : ∀ b, Item.step b ∈ everywhere (did P) → Item.step b ∈ everywhere [attempt ex] := by
    intro b seen
    rw [← keeping_never_tried P (fun out h => by cases h)] at seen
    have kept := step_mem_everywhere_keeping Lp.Ours (tried P) seen
    change Item.step b ∈ everywhere [Item.call (ownCall ex).made.call
      (keeping Lp.Ours (tried ex.run)) (ownCall ex).made.after]
    rw [split, CallView.tried_append, keeping_append, everywhere]
    exact List.mem_cons_of_mem _ (List.mem_append_left _
      (CallView.mem_everywhere_append.mpr (Or.inl kept)))
  have done := Lp.joinBooks_at_reached_ether forks fresh admits run heldAt token behave apart
    (Lp.landing_rootsOK landing) reached inAttempt rules1 rules0 asRead
  exact done

/-- **The books where a subscribed withdrawal's removal starts.** `Lp.joinBooks_at_reached` at the
place the bundle's frame reaches its second `DELEGATECALL`, in the world `st2` the actual prefix
`P` (`Lp.FirstLeg`) leaves: from the headline's `forks`, `read`, `sends`, `run`, `behave`,
`certain` and integrity's `same`, with the transaction's call the bundle's frame of the position
manager under one of the manager's forks, and `positionKept`: the position (its key and range) is
at `st2` what it was where the call's code started.

* the place is reached outside the manager (`reachedOutside_append`, the call's run being `P`
  followed by the rest of the frame's run, runs to an exit being unique);
* the steps that stood before it are steps the call tried (`keeping_never_tried`,
  `step_mem_everywhere_keeping`);
* the token, and currency 0 when it is a token, keep the rules along `P` (`Lp.firstLeg_rulesOver`);
* the position at `st2` is as read: `same` to where the call's code started, then
  `positionKept`. -/
theorem Lp.joinBooks_at_notified {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {books : RuleBooks}
    {gasFigure : Lp.GasFigure} {depth : Nat} {plain : Prop}
    (forks : UnderManagerForks hist)
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask depth plain)
    (certain : CertainThroughout hist readAt landing execution held)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) execution.running.state.world)
    {s st2 : Frame.State} {v : PositionManager.GasUnsubscribe.Vals}
    (hrun : execution.running = ⟨0, execution.frame.message.context, s⟩)
    (posm : Lp.RunsPosm execution.frame.message.context)
    (hfork : execution.frame.message.context.block.fork ∈ managerForks)
    {P : Frame.Run.Prefix ⟨0, execution.frame.message.context, s⟩
      ⟨0x1be1, execution.frame.message.context, st2⟩}
    (leg : Lp.FirstLeg execution.frame.message.context s v st2 P)
    (positionKept : Lp.position st2.world held.t = Lp.position execution.running.state.world held.t) :
    let W := st2.world
    let S := Lp.landingSeeds landing execution W held.t
    Lp.poolKey W held.t = held.pool ∧ (∃ Gh, RelOn S W Gh) ∧
      (∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S) ∧ LockFactsOn S W ∧
      PreApart (S ++ constantPres) ∧ Locked W ∧
      (0 < Lp.liquidity W held.t → held.pool.currency0.toU256.toNat < held.pool.currency1.toU256.toNat) ∧
      (books.forCurrency1.token.balance W manager < 2 ^ 127 →
        (held.pool.currency0 ≠ 0 → books.forCurrency0.token.balance W manager < 2 ^ 127) →
        0 < Lp.liquidity W held.t →
        ∀ x ≤ Lp.liquidity W held.t, ∀ i : Fin 2, Lp.owed W held.t x i < 2 ^ 127) ∧
      ∀ a, TokenState S books.forCurrency1.token 0 (Lp.callbackWorld W a) 0 ∧
        (∀ s, books.forCurrency1.allowance (Lp.callbackWorld W a) manager s = 0) ∧
        if held.pool.currency0 = 0 then totalEther (Lp.callbackWorld W a).state < 2 ^ 127
        else TokenState S books.forCurrency0.token 0 (Lp.callbackWorld W a) 0 ∧
          ∀ s, books.forCurrency0.allowance (Lp.callbackWorld W a) manager s = 0 :=
  (Lp.joinBooks_at_notified_ether forks read sends run behave certain same hrun posm hfork leg
    positionKept).2

end Blanc.V4

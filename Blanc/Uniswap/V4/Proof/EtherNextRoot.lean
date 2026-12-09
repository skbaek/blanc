import Blanc.Chain.EtherHistoryEntry
import Blanc.Chain.EtherHistoryTrace
import Blanc.Uniswap.V4.Proof.NextWorldsOuterRoot

/-! Ether accounting at the first and last observations of a native root. -/

namespace Blanc.V4.Proof.Owed

open Jaune Blanc.Chain

private theorem eventPoints_etherOuterPairs {a : Address} {code : ByteArray} {cut : Nat}
    (b : Nat) (c : Bool) (o : List (List Address)) (events : List Frame.Run.Event) :
    EtherOuterPairs a code cut (eventPoints b c o events) := by
  intro i p q hp hq _ _ _ _ _ _ _ edge _
  obtain ⟨po, pe, _, rfl⟩ := eventPoints_getElem b c events o i p hp
  obtain ⟨qo, qe, _, rfl⟩ := eventPoints_getElem b c events o (i + 1) q hq
  rcases edge with ⟨hv, hc⟩ | hp
  · cases qe with
    | visit => cases hv
    | exit =>
      unfold eventPoint at hc
      dsimp only at hc
      split at hc <;> cases hc
  · cases pe with
    | visit => exact (nomatch hp.1)
    | exit =>
      have hc := hp.2.2.2.1
      unfold eventPoint at hc
      dsimp only at hc
      split at hc <;> cases hc

private theorem root_raw_settled_ether {a : Address} {code : ByteArray} {cut : Nat}
    (b : Nat) (root : TopLevel.Execution) : EtherOuterPair a code cut (rawPoint b root) (settledPoint b root) := by
  intro hkept _ _ _ _ _ _ _ _
  have hcmt : Frame.settlementCommits root.frame root.outcome = true := hkept
  obtain ⟨out, gas, m, w, sub, trail, h⟩ := Frame.settlementCommits_iff.mp hcmt
  obtain ⟨e, he, hs⟩ := Except.bind_eq_ok h
  have hraw : (rawPoint b root).world = e.state.world := by
    unfold rawPoint
    dsimp only
    rw [he]
    cases e <;> rfl
  have hset : (settledPoint b root).world = w := by
    change root.settled = _ at h
    change settledWorld root = w
    unfold settledWorld
    rw [h]
  apply EtherMove.of_marker rfl
  rw [hraw, hset, settle_success_balance hs a]

private theorem root_etherOuterPairs {a : Address} {code : ByteArray} {cut : Nat}
    (b : Nat) (root : TopLevel.Execution) (hn : root.running.context.block.rules.stateGas = none) :
    EtherOuterPairs a code cut (rootPoints b root) := by
  rw [rootPoints_eq]
  have hm : EtherOuterPairs a code cut [rawPoint b root, settledPoint b root] :=
    etherOuterPairs_append (etherOuterPairs_single _) (etherOuterPairs_single _) fun p q hp hq => by
      cases hp
      cases hq
      exact root_raw_settled_ether b root
  apply etherOuterPairs_append (eventPoints_etherOuterPairs _ _ _ _) hm
  intro p q hp hq hkp _ _ _ hsafe hB _ _ _
  obtain ⟨ev, hev, _, hlast, hctx⟩ := eventsFrom_last root.run root.outcome rfl [] true true [] 0
  obtain ⟨o, ho⟩ := eventPoints_getLast? b (Frame.settlementCommits root.frame root.outcome) [] hev
  change (eventPoints b (Frame.settlementCommits root.frame root.outcome) []
    (Frame.Run.eventsFrom root.run [] true true [] 0)).getLast? = some p at hp
  rw [ho, Option.some.injEq] at hp
  subst p
  cases hq
  rw [lastPoint_kept b _ o hlast] at hkp
  have hfin := Frame.raw_commits_of_settlementCommits (Bool.and_eq_true_iff.mp hkp).2
  cases ev with
  | exit v =>
    have hfalse := hlast.2
    rw [hfin] at hfalse
    cases hfalse
  | visit v =>
    obtain ⟨out, s, hs⟩ := rawFinished_form hfin
    have hh := finalEvent_head_halt hlast hfin
    rw [hs] at hh
    have hraw : (rawPoint b root).world = s.world := by
      unfold rawPoint
      dsimp only
      rw [hs]
      rfl
    have hlocal : v.node.start.context.block.rules.stateGas = none := by
      have hc : v.node.start.context :: v.enclosing = root.running.context :: [] := hctx b true o
      rw [(List.cons.inj hc).1]
      exact hn
    apply EtherMove.of_marker rfl
    rw [hraw]
    exact finished_node_balance_mono hlocal (hB rfl) (hsafe v rfl) hh

private theorem enterWith_running_world {f : Frame} {s : Frame.State} {r : Frame.Running}
    (h : enterWith f s = .run r) : f.message.transfer f.enteredWorld = .ok r.state.world := by
  unfold enterWith at h
  rcases ht : f.message.transfer f.enteredWorld with fault | world <;> simp only [ht] at h
  · cases h
  · rcases hc : f.message.codeAddress with _ | address <;> simp only [hc] at h
    · cases h; rfl
    · split at h
      · cases h
      · cases h; rfl

private theorem enterWith_done_balance {f : Frame} {s : Frame.State} {out : Bytes}
    {gas : Nat} {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (h : enterWith f s = .done (.ok (.success out gas meter w sub trail))) (a : Address) :
    ∃ t, f.message.transfer f.enteredWorld = .ok t ∧ bal w.state a = bal t.state a := by
  unfold enterWith at h
  rcases ht : f.message.transfer f.enteredWorld with fault | world <;> simp only [ht] at h
  · cases h
  · rcases hc : f.message.codeAddress with _ | address <;> simp only [hc] at h
    · cases h
    · split at h
      · obtain ⟨_, hr, hs⟩ := Except.bind_eq_ok (Frame.Entry.done.inj h)
        exact ⟨world, rfl, (settle_success_balance hs a).trans
          (congrArg (fun ww : World => bal ww.state a) (runPrecompile_world _ hr))⟩
      · cases h

private theorem top_enter_bound {input : TopLevel.Input} {f : Frame} {refund : Nat}
    (hn : input.message.context.block.rules.stateGas = none)
    (h : TopLevel.prepare input = .ok (.frame f.message f.checkpoint refund))
    (hB : totalEther input.checkpoint.world.state < 2 ^ 256) :
    totalEther f.enteredWorld.state < 2 ^ 256 := by
  rw [totalEther_enteredWorld]
  exact lt_of_le_of_lt (prepare_fle hn (le_refl (totalEther input.checkpoint.world.state)) h) hB

private theorem topEntry_etherMove {a : Address} {f : Frame} {root : TopLevel.Execution} {b : Nat} {q : Point}
    (h : (rootPoints b root).head? = some q)
    (ht : f.message.transfer f.enteredWorld = .ok root.running.state.world)
    (hB : totalEther f.enteredWorld.state < 2 ^ 256)
    (hctx : root.running.context = f.message.context)
    (hcaller : f.message.context.caller ≠ a)
    (hpay : f.message.transfersValue = false → f.message.context.value = 0)
    (hquiet : ∀ v, q.visit = some v → RunsAs a v.node.start.context = true → spawnOf v = none) :
    EtherMove a {world := f.checkpoint.world, block := b} q := by
  obtain ⟨events, he⟩ := eventsFrom_head root.run [] true true [] 0
  rw [rootPoints_eq, Frame.Run.events, he, List.head?_append, eventPoints_head?, Option.some_or,
    Option.some.injEq] at h
  subst q
  have hin := transfer_balance_incoming ht hB hcaller hpay
  have hbal := congrArg U256.toNat (enteredWorld_balance a f)
  change bal f.enteredWorld.state a = bal f.checkpoint.world.state a at hbal
  rw [hbal] at hin
  let v : Frame.Run.Visit := ⟨⟨root.running, root.outcome, root.run⟩, [], true, true, []⟩
  have hq (hm : RunsAs a root.running.context = true) : spawnOf v = none := hquiet v rfl hm
  unfold EtherMove pointEtherFlight pointEtherSlack
  change (if RunsAs a root.running.context = true then
      (match spawnOf v with
        | some sp => if sp.child.message.transfersValue then sp.child.message.context.value.toNat else 0
        | none => 0) else 0) +
    (if true = true ∧ RunsAs a root.running.context = true then root.running.context.value.toNat else 0) +
    bal f.checkpoint.world.state a ≤ 0 + 0 + bal root.running.state.world.state a
  cases hm : RunsAs a root.running.context with
  | false =>
    have hr : f.message.context.recipient ≠ a := by
      intro hr
      rw [hctx, RunsAs, hr, beq_self_eq_true] at hm
      cases hm
    rw [ite_eq_right hr] at hin
    simp only [Bool.false_eq_true, and_false, ↓reduceIte, Nat.zero_add, Nat.add_zero]
    exact hin.ge
  | true =>
    have hr : f.message.context.recipient = a := beq_iff_eq.mp (hctx ▸ hm)
    rw [ite_eq_left hr] at hin
    simp only [hq hm, and_self, ↓reduceIte, Nat.zero_add, hctx]
    rw [hin, Nat.add_comm]

private theorem entryDone_etherMove {a : Address} {f : Frame} {b : Nat} {top : Frame.TopResult}
    (htop : f.runTop = .ok top) (he : top.root = none) (hf : top.result.failed = false)
    (hcaller : f.message.context.caller ≠ a)
    (hpay : f.message.transfersValue = false → f.message.context.value = 0)
    (hB : totalEther f.enteredWorld.state < 2 ^ 256) :
    EtherMove a {world := f.checkpoint.world, block := b}
      {world := resultWorld f top.result, block := b, restored := top.result.failed} := by
  have ht := Frame.runTop_root htop
  rw [he] at ht
  cases hen : enterWith f f.checkpoint with
  | run r => rw [hen] at ht; cases ht
  | done res =>
    unfold Frame.runTop at htop
    rw [hen] at htop
    obtain ⟨result, hr, hf'⟩ := map_ok_source htop
    cases hf'
    rw [hr] at hen
    cases result with
    | halt | revert => cases hf
    | success out gas meter w sub trail =>
      obtain ⟨t, htransfer, hw⟩ := enterWith_done_balance hen a
      have hinc := transfer_balance_incoming htransfer hB hcaller hpay
      have hbal := congrArg U256.toNat (enteredWorld_balance a f)
      change bal f.enteredWorld.state a = bal f.checkpoint.world.state a at hbal
      rw [hbal] at hinc
      apply EtherMove.of_marker rfl
      change bal f.checkpoint.world.state a ≤ bal w.state a
      rw [hw, hinc]
      exact Nat.le_add_right _ _

/-- The actual top-level message records preparation, the root entry or immediate result,
and the raw and settled exit. Each possible payer is justified by the operation's input. -/
theorem top_etherTrace {input : TopLevel.Input} {run : TopLevel.Result} (a : Address) (code : ByteArray)
    (cut b : Nat) (hsize : 23 < code.size)
    (hn : input.message.context.block.rules.stateGas = none)
    (hcaller : input.checkpoint.world.state.getCode a = code → input.message.context.caller ≠ a)
    (hpay : input.message.transfersValue = false → input.message.context.value = 0)
    (hB : cut ≤ b → totalEther input.checkpoint.world.state < 2 ^ 256)
    (h : TopLevel.run input = .ok run) :
    EtherOuterTrace a code cut input.checkpoint.world.state (run.settlement input).state (topPoints b run) := by
  cases run with
  | refused rf => cases rf <;> exact EtherOuterTrace.nil _ _ _ _
  | frame f refund top =>
    obtain ⟨hp, htop⟩ := topRun_frame_sources h
    obtain ⟨hbal, hcode, hc, hv, htr⟩ := topPrepare_etherCuts hn hp a hsize
    have hfrom (hs : f.checkpoint.world.state.getCode a = code) : f.message.context.caller ≠ a :=
      hc ▸ hcaller (hcode hs)
    have hvalue (he : f.message.transfersValue = false) : f.message.context.value = 0 :=
      hv ▸ hpay (htr ▸ he)
    let checkpoint : Point := {world := f.checkpoint.world, block := b}
    have hfirst p (hh : (topPoints b (.frame f refund top)).head? = some p) :
        Plain p ∧ (input.checkpoint.world.state.getCode a = code → cut ≤ p.block →
          bal input.checkpoint.world.state a ≤ bal p.world.state a) := by
      change some checkpoint = some p at hh
      cases hh
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => hbal.ge⟩
    have hnonempty : topPoints b (.frame f refund top) ≠ [] := by
      intro he
      change checkpoint :: _ = [] at he
      cases he
    cases hr : top.root with
    | none =>
      refine ⟨?_, hfirst, ?_, fun h => (hnonempty h).elim⟩
      · simp only [topPoints, hr]
        apply etherOuterPairs_append (xs := [checkpoint]) (etherOuterPairs_single _) (etherOuterPairs_single _)
        intro p q hp' hq' _ hrest hcode' _ _ _ _ _ hcut
        cases hp'
        cases hq'
        exact entryDone_etherMove htop hr hrest
          (hfrom hcode') hvalue (top_enter_bound hn hp (hB hcut))
      · intro p hp'
        simp only [topPoints, hr, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hp'
        subst p
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, (topSettlement_state input f refund top).symm⟩
    | some r =>
      let root := TopLevel.Execution.ofEntry f r
      have hent : (TopLevel.Result.frame f refund top).execution? = some root := by
        simp only [TopLevel.Result.execution?, hr, Option.map_some, root]
      obtain ⟨_, hen⟩ := topLevel_root_prepared h hent
      obtain ⟨hctx, hnr⟩ := topLevel_root_context hn h hent
      refine ⟨?_, hfirst, ?_, fun h => (hnonempty h).elim⟩
      · simp only [topPoints, hr]
        apply etherOuterPairs_append (xs := [checkpoint]) (ys := rootPoints b root) (etherOuterPairs_single _)
          (root_etherOuterPairs b root hnr)
        intro p q hp' hq' _ _ hcode' _ _ _ hquiet _ hcut
        cases hp'
        have hqmem : q ∈ rootPoints b root := List.mem_of_getElem? (by
          rw [← List.head?_eq_getElem?]; exact hq')
        have hblock : q.block = b := rootPoints_block root q hqmem
        exact topEntry_etherMove hq' (enterWith_running_world hen)
          (top_enter_bound hn hp (hB (hblock ▸ hcut))) hctx (hfrom hcode') hvalue hquiet
      · intro p hp'
        simp only [topPoints, hr, rootPoints_eq, ← List.cons_append, List.getLast?_append,
          List.getLast?_cons_cons, List.getLast?_singleton, Option.some_or, Option.some.injEq] at hp'
        subst p
        have hset : root.settled = .ok top.result := Frame.runTop_settled htop hr
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
        change (settledWorld root).state = _
        unfold settledWorld
        rw [hset, topSettlement_state]
        cases top.result <;> rfl

end Blanc.V4.Proof.Owed

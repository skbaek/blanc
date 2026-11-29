import Blanc.Chain.SpineStep
import Blanc.Uniswap.V4.Proof.SegmentGetterGroupCheck
import Blanc.Uniswap.V4.Proof.SolvencyTransport

/-! Native accounting-word preservation from the checked reader spine obligations. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.V4

private theorem next_nonstore_words {r : Frame.Running} {n : NextOp} {pc : Nat}
    {s : Frame.State} (notSStore : n ≠ .plain .sstore) (notTStore : n ≠ .plain .tstore)
    (stepEq : NextOp.step r n = .next pc s)
    (code : (r.state.world.state.get manager).code.size ≠ 0) : WordsEq r.state.world s.world := by
  have ofWorld : s.world = r.state.world → WordsEq r.state.world s.world := by
    rintro h
    rw [h]
    exact WordsEq.refl _
  cases n with
  | push | dupn | swapn | exchange =>
    obtain ⟨ok, _⟩ := ofHalt_next stepEq
    obtain ⟨_, _, rfl⟩ := liftMachine_ok ok
    exact WordsEq.refl _
  | message op =>
    -- A message that advances directly may update its creator's nonce. The protected
    -- storage account and all transient storage are preserved by that operation.
    have next := MessageOp.Outcome.toStep_wk (pc := r.pc + (NextOp.message op).size)
      (MessageOp.step_wkn r.context (restoreRel_closed _ _ _ rfl) r.state
        ⟨rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩ op)
    change StepWK _ (NextOp.step r (.message op)) at next
    rw [stepEq] at next
    obtain ⟨sameTransient, sameOther, sameOwn⟩ := next
    refine ⟨fun key => ?_, fun key => ?_⟩
    · unfold sload
      by_cases address : manager = r.context.recipient
      · rw [address] at code ⊢
        rw [(sameOwn code).1]
      · rw [sameOther manager address]
    · unfold tload
      rw [sameTransient]
  | plain op =>
    apply ofWorld
    obtain ⟨ok, _⟩ := ofHalt_next stepEq
    simp only [PlainOp.step, PlainOp.stepCore] at ok
    cases familyEq : PlainOp.family op with
    | word row | shuffle row | memory row =>
      rw [familyEq] at ok
      obtain ⟨_, _, rfl⟩ := liftMachine_ok ok
      rfl
    | log row =>
      rw [familyEq] at ok
      have preserves := Frame.State.liftLog_keeps r.state (row.step r.context r.state.machine)
      change r.state.liftLog (row.step r.context r.state.machine) = .ok s at ok
      rw [ok] at preserves
      exact preserves.1
    | read row =>
      rw [familyEq] at ok
      have preserves := Frame.State.liftRead_keeps r.context.block.rules
        (row.step r.context.block.rules r.context r.state.readView) r.state
      change r.state.liftRead r.context.block.rules
        (row.step r.context.block.rules r.context r.state.readView) = .ok s at ok
      rw [ok] at preserves
      exact preserves.1
    | store kind =>
      have isStore : op = .sstore ∨ op = .tstore := by
        cases op <;> simp only [PlainOp.family, reduceCtorEq, true_or, or_true] at familyEq ⊢
      rcases isStore with rfl | rfl
      · exact (notSStore rfl).elim
      · exact (notTStore rfl).elim

private theorem next_words {r : Frame.Running} {pc : Nat} {s : Frame.State}
    (stepEq : step r = .ok (.next pc s))
    (notSStore : r.getOp ≠ some (.next (.plain .sstore)))
    (notTStore : r.getOp ≠ some (.next (.plain .tstore)))
    (code : (r.state.world.state.get manager).code.size ≠ 0) : WordsEq r.state.world s.world := by
  unfold step at stepEq
  cases opEq : r.getOp with
  | none => rw [opEq] at stepEq; cases stepEq
  | some op =>
    rw [opEq] at stepEq
    cases op with
    | halt l =>
      simp only [Except.map] at stepEq
      split at stepEq <;> cases stepEq
    | jump j =>
      have same := JumpOp.runCore_wk (R := fun st τ =>
        st = r.state.world.state ∧ τ = r.state.world.transientStorage) r.pc r.context ⟨rfl, rfl⟩ j
      simp only [JumpOp.step] at stepEq
      split at stepEq
      · rename_i p he
        rw [he] at same
        cases stepEq
      · rename_i pc next he
        rw [he] at same
        cases stepEq
        obtain ⟨hstate, htrans⟩ := same
        exact ⟨fun k => by unfold sload; rw [hstate], fun k => by unfold tload; rw [htrans]⟩
    | next n =>
      exact next_nonstore_words
        (fun h => notSStore (h ▸ opEq)) (fun h => notTStore (h ▸ opEq)) (Except.ok.inj stepEq) code

/-- A checked spine node does not open a child, including one completed at entry. -/
theorem getterOb_no_spawn {H : List Bytes} {w : Frame.Run.Node}
    (ob : getterOb.At H w) : nodeSpawn w = none := by
  have noCall : IsCallNode w = false := Bool.eq_false_iff.mpr ob.2.2.1
  unfold nodeSpawn spawnOf bare IsCallNode at *
  cases head : w.head <;> first | rfl | (rw [head] at noCall; cases noCall)

private theorem getter_next {H : List Bytes} {w n : Frame.Run.Node}
    (ob : getterOb.At H w) (hn : w.parentNext = some n)
    (code : (w.start.state.world.state.get manager).code.size ≠ 0) :
    WordsEq w.start.state.world n.start.state.world ∧
      (n.start.state.world.state.get manager).code.size ≠ 0 := by
  have noCall : IsCallNode w = false := Bool.eq_false_iff.mpr ob.2.2.1
  rcases w with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd => cases hn
  | callDone | callRan => cases noCall
  | next hs rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hn
    subst n
    exact ⟨next_words hs (fun h => ob.1 ⟨h, ⟨_, _, rfl⟩⟩) ob.2.1 code,
      fun h => code ((step_code (a := manager) code hs) ▸ h)⟩

/-- At every node on a checked getter spine the manager has its original accounting words. -/
theorem getterSpine_words {F m : Frame.Run.Node} (hist : SpineHist getterOb [] F)
    (entryCode : (F.start.state.world.state.get manager).code.size ≠ 0)
    (hm : m ∈ Frame.Run.spine F.run) : WordsEq F.start.state.world m.start.state.world := by
  have atIndex : ∀ (i : Nat) (n : Frame.Run.Node), (Frame.Run.spine F.run)[i]? = some n →
      WordsEq F.start.state.world n.start.state.world ∧
        (n.start.state.world.state.get manager).code.size ≠ 0 := by
    intro i
    induction i with
    | zero =>
      intro n hn
      rcases F with ⟨r, out, run⟩
      rw [spine_zero run, Option.some.injEq] at hn
      cases hn
      exact ⟨WordsEq.refl _, entryCode⟩
    | succ i ih =>
      intro n hn
      let prev := (Frame.Run.spine F.run)[i]'(Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp hn).1)
      have hprev : (Frame.Run.spine F.run)[i]? = some prev := List.getElem?_eq_getElem _
      obtain ⟨old, code⟩ := ih prev hprev
      obtain ⟨next, code'⟩ :=
        getter_next (HistOk.getElem hist hprev) (spine_next F.run i prev n hprev hn) code
      exact ⟨old.trans next, code'⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  exact (atIndex i m hi).1

end Blanc.V4.Proof

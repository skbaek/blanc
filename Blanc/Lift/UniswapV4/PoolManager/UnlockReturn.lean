import Blanc.Lift.CallKeep
import Blanc.Lift.SpineHashes
import Blanc.Lift.UniswapV4.PoolManager.GasUnlock
import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice
import Blanc.Lift.UniswapV4.PoolManager.SwapWorldKit
import Blanc.Lift.UniswapV4.PoolManager.LockFlag

/-! Storage effects of the deployed unlock callback's successful return block. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

private def worldOnlyTail : SFunc → Bool
  | .next n f => nextOpPreservesWorld n && worldOnlyTail f
  | .last .return_ => true
  | _ => false

private theorem tail_world {nd : Frame.Run.Node} {f : SFunc}
    (run : SFunc.RunSpine cert nd f none) (linear : worldOnlyTail f = true)
    (m : Frame.Run.Node) (mem : m ∈ Frame.Run.spine nd.run) :
    m.start.state.world = nd.start.state.world := by
  induction f generalizing nd with
  | next n f ih =>
    cases run with
    | next _ op next _ tail =>
      obtain ⟨preserves, rest⟩ := Bool.and_eq_true_iff.mp linear
      rw [spine_of_parentNext_some next, List.mem_cons] at mem
      rcases mem with rfl | mem
      · rfl
      · exact (ih tail rest mem).trans (NextOp.Run.world_eq_of_preservesWorld preserves op)
  | last l =>
    cases run with
    | last _ _ next _ =>
      rw [spine_of_parentNext_none next, List.mem_singleton] at mem
      rw [mem]
  | pcAt | dest | jump | branch | branchTo | callNext | ret | undefined => cases linear

private theorem finish_after {n nx m : Frame.Run.Node} (next : n.parentNext = some nx)
    (mem : m ∈ Frame.Run.spine n.run) (fin : IsFinishNode m = true) :
    m ∈ Frame.Run.spine nx.run := by
  rw [spine_of_parentNext_some next, List.mem_cons] at mem
  rcases mem with rfl | member
  · have terminal := (isFinishNode_end fin).1
    rw [next] at terminal
    cases terminal
  · exact member

private theorem unlock_relock_tail {nd m : Frame.Run.Node}
    (run : SFunc.RunSpine cert nd t_2381_c36 none)
    (mem : m ∈ Frame.Run.spine nd.run) (fin : IsFinishNode m = true) :
    let a := nd.start.context.recipient
    let w := nd.start.state.world
    let final := m.start.state.world
    final.state = w.state ∧
    (final.transientStorage.getD a .empty).get unlockedSlotU256 = 0 ∧
    (∀ k, k ≠ unlockedSlotU256 →
      (final.transientStorage.getD a .empty).get k = (w.transientStorage.getD a .empty).get k) ∧
    ∀ b, b ≠ a → final.transientStorage.getD b .empty = w.transientStorage.getD b .empty := by
  dsimp only
  dsimp only [t_2381_c36] at run
  cases run with | next _ op1 nx1 _ run =>
  cases run with | next _ op2 nx2 _ run =>
  cases run with | next _ op3 nx3 _ run =>
  cases run with | next _ op4 nx4 _ run =>
  cases run with | next _ op5 nx5 _ run =>
  cases run with | next _ op6 nx6 _ tail =>
  obtain ⟨stack4, _, w4⟩ := step_push op4
  obtain ⟨stack5, _, w5⟩ := step_push op5
  rw [stack4] at stack5
  obtain ⟨_, _, persistent, written, otherKey, otherAccount⟩ := step_tstore_world stack5 op6
  have w3 := NextOp.Run.world_eq_of_preservesWorld (by rfl) op3
  have before := w5.trans (w4.trans (w3.trans ((step_push op2).2.2.trans (step_push op1).2.2)))
  have ctx := (Blanc.Lift.parentNext_context nx5).1.trans ((Blanc.Lift.parentNext_context nx4).1.trans
    ((Blanc.Lift.parentNext_context nx3).1.trans ((Blanc.Lift.parentNext_context nx2).1.trans (Blanc.Lift.parentNext_context nx1).1)))
  have last := tail_world tail (by decide +kernel) m
    (finish_after nx6 (finish_after nx5 (finish_after nx4 (finish_after nx3
      (finish_after nx2 (finish_after nx1 mem fin) fin) fin) fin) fin) fin)
  rw [ctx] at written otherKey otherAccount
  rw [before] at persistent otherKey otherAccount
  rw [last]
  exact ⟨persistent, written, otherKey, otherAccount⟩

/-- The return segment clears the manager's lock after all posted deltas net to zero. -/
def UnlockReturnWords (nd m : Frame.Run.Node) : Prop :=
    let a := nd.start.context.recipient
    let w := nd.start.state.world
    let final := m.start.state.world
    (w.transientStorage.getD a .empty).get countSlotU256 = 0 ∧
    final.state = w.state ∧
    (final.transientStorage.getD a .empty).get unlockedSlotU256 = 0 ∧
    (∀ k, k ≠ unlockedSlotU256 →
      (final.transientStorage.getD a .empty).get k = (w.transientStorage.getD a .empty).get k) ∧
    ∀ b, b ≠ a → final.transientStorage.getD b .empty = w.transientStorage.getD b .empty

/-- The deployed return block accepts a zero outstanding-delta count and clears the lock.
It preserves persistent storage and every other transient word at its finishing node. -/
theorem unlock_return_words {nd m : Frame.Run.Node} {out : Bytes} {sf : Frame.State}
    (run : SFunc.RunSpine cert nd t_2359_c36 none) (ok : nd.exit = .ok (.finished out sf))
    (mem : m ∈ Frame.Run.spine nd.run) (fin : IsFinishNode m = true) :
    UnlockReturnWords nd m := by
  dsimp only [UnlockReturnWords]
  dsimp only [t_2359_c36] at run
  cases run with | dest _ nx0 burn run =>
  cases run with | next _ op1 nx1 _ run =>
  cases run with | next _ op2 nx2 _ run =>
  cases run with | next _ op3 nx3 _ run =>
  cases run with | next _ op4 nx4 _ run =>
  obtain ⟨slot, _, w2⟩ := step_push op2
  obtain ⟨count, _, w3⟩ := step_tload slot op3
  obtain ⟨dest, _, w4⟩ := step_push op4
  have before := w2.trans ((NextOp.Run.world_eq_of_preservesWorld (by rfl) op1).trans burn.world_eq)
  have ctx := (Blanc.Lift.parentNext_context nx2).1.trans ((Blanc.Lift.parentNext_context nx1).1.trans (Blanc.Lift.parentNext_context nx0).1)
  have exitEq := (Blanc.Lift.parentNext_context nx4).2.trans ((Blanc.Lift.parentNext_context nx3).2.trans
    ((Blanc.Lift.parentNext_context nx2).2.trans ((Blanc.Lift.parentNext_context nx1).2.trans ((Blanc.Lift.parentNext_context nx0).2.trans ok))))
  cases run with
  | succ _ _ _ _ nx5 _ reverted =>
    have exitRev := (Blanc.Lift.parentNext_context nx5).2.trans exitEq
    exact False.elim (runp_revertOnly_fin (P := fun _ _ => False) (by decide +kernel)
      (reverted.toRunP (ex := .finished out sf) (VisitOf.self _) (fun _ => exitRev)))
  | zero _ _ nx5 popped tail =>
    have stack := popped.stack_eq
    rw [dest, count, before, ctx] at stack
    have zero := (List.cons.inj (List.cons.inj stack).2).1
    have rest := unlock_relock_tail tail (finish_after nx5 (finish_after nx4
      (finish_after nx3 (finish_after nx2 (finish_after nx1 (finish_after nx0 mem fin) fin) fin) fin) fin) fin) fin
    have world := popped.world_eq.trans (w4.trans (w3.trans before))
    have context := (Blanc.Lift.parentNext_context nx5).1.trans ((Blanc.Lift.parentNext_context nx4).1.trans
      ((Blanc.Lift.parentNext_context nx3).1.trans ctx))
    dsimp only at rest
    rw [world, context] at rest
    exact ⟨zero, rest⟩

private def decodesReturn : SFunc → Bool
  | .next n f => nextOpPreservesWorld n && decodesReturn f
  | .dest f => decodesReturn f
  | .branch f g => decodesReturn f && decodesReturn g
  | .jump k => k == 36
  | .callNext k f => k == 138 && decodesReturn f
  | .last .revert => true
  | _ => false

/-- A successful callback decoder reaches the count check with the same world. -/
private def ReachesCountCheck (nd m : Frame.Run.Node) : Prop :=
  ∃ gate, SFunc.RunSpine cert gate t_2359_c36 none ∧ m ∈ Frame.Run.spine gate.run ∧
    gate.start.context = nd.start.context ∧ gate.start.state.world = nd.start.state.world ∧
    gate.exit = nd.exit

private theorem transfer_count_check {a b m : Frame.Run.Node}
    (ctx : b.start.context = a.start.context) (world : b.start.state.world = a.start.state.world)
    (exit : b.exit = a.exit) (found : ReachesCountCheck b m) : ReachesCountCheck a m := by
  obtain ⟨gate, run, mem, c, w, e⟩ := found
  exact ⟨gate, run, mem, c.trans ctx, w.trans world, e.trans exit⟩

private theorem decoder_count_check {nd m : Frame.Run.Node} {f : SFunc}
    {out : Bytes} {sf : Frame.State} (run : SFunc.RunSpine cert nd f none)
    (decoder : decodesReturn f = true) (ok : nd.exit = .ok (.finished out sf))
    (mem : m ∈ Frame.Run.spine nd.run) (fin : IsFinishNode m = true) : ReachesCountCheck nd m := by
  induction f generalizing nd with
  | next n f ih =>
    obtain ⟨preserves, rest⟩ := Bool.and_eq_true_iff.mp decoder
    cases run with | next _ op nx _ tail =>
    obtain ⟨c, e⟩ := Blanc.Lift.parentNext_context nx
    exact transfer_count_check c (NextOp.Run.world_eq_of_preservesWorld preserves op) e
      (ih tail rest (e.trans ok) (finish_after nx mem fin))
  | dest f ih =>
    cases run with | dest _ nx burn tail =>
    obtain ⟨c, e⟩ := Blanc.Lift.parentNext_context nx
    exact transfer_count_check c burn.world_eq e (ih tail decoder (e.trans ok) (finish_after nx mem fin))
  | branch f g left right =>
    obtain ⟨hf, hg⟩ := Bool.and_eq_true_iff.mp decoder
    cases run with
    | zero _ _ nx pb tail =>
      obtain ⟨c, e⟩ := Blanc.Lift.parentNext_context nx
      exact transfer_count_check c pb.world_eq e (left tail hf (e.trans ok) (finish_after nx mem fin))
    | succ _ _ _ _ nx pb tail =>
      obtain ⟨c, e⟩ := Blanc.Lift.parentNext_context nx
      exact transfer_count_check c pb.world_eq e (right tail hg (e.trans ok) (finish_after nx mem fin))
  | jump k =>
    have key : k = 36 := beq_iff_eq.mp decoder
    subst k
    cases run with | jump _ hg _ nx pb tail =>
    have entry : cert.prog[36]? = some t_2359_c36 := rfl
    cases Option.some.inj (hg.symm.trans entry)
    exact ⟨_, tail, finish_after nx mem fin, (Blanc.Lift.parentNext_context nx).1, pb.world_eq, (Blanc.Lift.parentNext_context nx).2⟩
  | callNext k f ih =>
    obtain ⟨hk, rest⟩ := Bool.and_eq_true_iff.mp decoder
    have key : k = 138 := beq_iff_eq.mp hk
    subst k
    have entry : cert.prog[138]? = some t_2e2e_c138 := rfl
    obtain ⟨nx, mid, d, hn, pop, callee, _, hm, cont⟩ := run.internalCall_before_boundary
      (entry := fun _ => false) (fun _ _ bad => by cases bad) entry (by decide +kernel)
      mem (by rw [fin, Bool.or_true])
    obtain ⟨c, e⟩ := Blanc.Lift.parentNext_context hn
    have ce := callee.end_context
    have w := callee.world_eq_of_tree entriesNoWorldWrite_ok (by decide +kernel)
    exact transfer_count_check (ce.1.trans c) (w.trans pop.world_eq) (ce.2.trans e)
      (ih cont rest (ce.2.trans (e.trans ok)) hm)
  | last l =>
    cases l with
    | revert =>
      exact False.elim (runp_revertOnly_fin (P := fun _ _ => False) (f := .last .revert) rfl
        (run.toRunP (ex := .finished out sf) (VisitOf.self _) (fun _ => ok)))
    | _ => cases decoder
  | pcAt | branchTo | ret | undefined => cases decoder

private theorem reaches_after_step {n nx m : Frame.Run.Node}
    (next : n.parentNext = some nx) (world : nx.start.state.world = n.start.state.world)
    {out : Bytes} {sf : Frame.State} (ok : n.exit = .ok (.finished out sf))
    (mem : m ∈ Frame.Run.spine n.run) (fin : IsFinishNode m = true)
    (tail : nx.exit = .ok (.finished out sf) → m ∈ Frame.Run.spine nx.run → ReachesCountCheck nx m) :
    ReachesCountCheck n m :=
  let ce := Blanc.Lift.parentNext_context next
  transfer_count_check ce.1 world ce.2 (tail (ce.2.trans ok) (finish_after next mem fin))

private theorem resumed_check {nd m : Frame.Run.Node} {out : Bytes} {sf : Frame.State}
    (run : SFunc.RunSpine cert nd t_2353_c218 none) (ok : nd.exit = .ok (.finished out sf))
    (mem : m ∈ Frame.Run.spine nd.run) (fin : IsFinishNode m = true) : ReachesCountCheck nd m := by
  dsimp only [t_2353_c218] at run
  cases run with | next _ op1 h1 _ run =>
  apply reaches_after_step h1 (step_push op1).2.2 ok mem fin
  intro ok mem
  cases run with | next _ op2 h2 _ run =>
  apply reaches_after_step h2 (NextOp.Run.world_eq_of_preservesWorld (by rfl) op2) ok mem fin
  intro ok mem
  cases run with | next _ op3 h3 _ run =>
  apply reaches_after_step h3 (step_push op3).2.2 ok mem fin
  intro ok mem
  cases run with
  | zero _ _ nx pb tail =>
    apply reaches_after_step nx pb.world_eq ok mem fin
    exact fun _ member => ⟨_, tail, member, rfl, rfl, rfl⟩
  | succ _ _ _ _ nx pb tail =>
    apply reaches_after_step nx pb.world_eq ok mem fin
    exact fun good member => decoder_count_check tail (by decide +kernel) good member fin

/-- Every successful resumption after the unlock callback reaches the same zero-count check
and relocks with the callback's other storage effects preserved. -/
theorem unlock_after_callback_words {nd m : Frame.Run.Node} {out : Bytes} {sf : Frame.State}
    (run : SFunc.RunSpine cert nd
      (.next (.plain (.swap 0)) (.next (.plain (.dup 1)) (.next (.plain .iszero)
        (.next (.push [0x24, 0xc2] (by decide)) (.branch t_2353_c218 t_24c2_c218))))) none)
    (ok : nd.exit = .ok (.finished out sf)) (mem : m ∈ Frame.Run.spine nd.run)
    (fin : IsFinishNode m = true) : UnlockReturnWords nd m := by
  suffices reaches : ReachesCountCheck nd m by
    obtain ⟨gate, tail, member, c, w, e⟩ := reaches
    have words := unlock_return_words tail (e.trans ok) member fin
    unfold UnlockReturnWords at words ⊢
    rwa [c, w] at words
  cases run with | next _ op h _ run =>
  apply reaches_after_step h (NextOp.Run.world_eq_of_preservesWorld (by rfl) op) ok mem fin
  intro ok mem
  cases run with | next _ op h _ run =>
  apply reaches_after_step h (NextOp.Run.world_eq_of_preservesWorld (by rfl) op) ok mem fin
  intro ok mem
  cases run with | next _ op h _ run =>
  apply reaches_after_step h (NextOp.Run.world_eq_of_preservesWorld (by rfl) op) ok mem fin
  intro ok mem
  cases run with | next _ op h _ run =>
  apply reaches_after_step h (step_push op).2.2 ok mem fin
  intro ok mem
  cases run with
  | zero _ _ nx pb tail =>
    apply reaches_after_step nx pb.world_eq ok mem fin
    exact fun good member => resumed_check tail good member fin
  | succ _ _ _ _ nx _ reverted =>
    have bad := runp_revertOnly_fin (P := fun _ _ => False) (f := t_24c2_c218) (by decide +kernel)
      (reverted.toRunP (ex := .finished out sf) (VisitOf.self _)
        (fun _ => (Blanc.Lift.parentNext_context nx).2.trans ok))
    exact bad.elim

end Blanc.Lift.UniswapV4.PoolManager

namespace Blanc.Lift.UniswapV4.PoolManager.GasUnlock

open Jaune Blanc.Lift

/-- Follow the successful unlock reply to its 64-byte copy, keeping
the return data and the caller's saved continuation. -/
private theorem unlock_successfulReplyHeader {ctx : CallContext} {s0 : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G c : Nat} {output : Bytes}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h0 : Sh W s0 (1 :: 0xa0 :: 0x48c89491 :: S) m G c)
    (reply0 : s0.machine.returnData = output) (replySize : output.length = 64)
    (gas : c + 56 ≤ G) (room : S.length + 16 < 1024) :
    Reach ⟨0x234c, ctx, s0⟩ fun r => r.pc = 0x2421 ∧ r.context = ctx ∧
      Sh W r.state (0xa0 :: 0x0 :: 0x40 :: 0x40 :: 0xa0 :: 0x48c89491 :: S) m G (c + 56) ∧
      r.state.machine.returnData = output := by
  refine replyWordStep h0 reply0 (post := 0xa0 :: 0x1 :: 0x48c89491 :: S)
    (cost := 3) (spent := c + 3) (by
      exact Forward.step_swap (r := ⟨0x234c, ctx, s0⟩) (n := 0) (dec_plain hc (nextAt_trie (pc := 0x234c) (by decide +kernel)))
        (by dsimp only; rw [h0.stack]; rfl) (by change 3 ≤ s0.machine.gasLeft; rw [h0.gas]; omega))
    (by omega) (by omega) fun s1 h1 reply1 => ?_
  refine replyWordStep h1 reply1 (post := 0x1 :: 0xa0 :: 0x1 :: 0x48c89491 :: S)
    (cost := 3) (spent := c + 6) (by
      have advanced := Forward.step_dup (r := ⟨0x234d, ctx, s1⟩) (n := 1) (dec_plain hc (nextAt_trie (pc := 0x234d) (by decide +kernel)))
        (by dsimp only; rw [h1.stack]; rfl) (by change 3 ≤ s1.machine.gasLeft; rw [h1.gas]; omega) (by dsimp only; rw [h1.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h1.stack] at advanced
      exact advanced)
    (by omega) (by omega) fun s2 h2 reply2 => ?_
  refine replyWordStep h2 reply2 (post := 0x0 :: 0xa0 :: 0x1 :: 0x48c89491 :: S)
    (cost := 3) (spent := c + 9) (by
      exact Forward.step_unary (r := ⟨0x234e, ctx, s2⟩) (op := .iszero) rfl (dec_plain hc (nextAt_trie (pc := 0x234e) (by decide +kernel))) h2.stack
        (by change 3 ≤ s2.machine.gasLeft; rw [h2.gas]; omega) (by simp only [List.length_cons]; omega))
    (by omega) (by omega) fun s3 h3 reply3 => ?_
  refine replyWordStep h3 reply3 (post := 0x24c2 :: 0x0 :: 0xa0 :: 0x1 :: 0x48c89491 :: S)
    (cost := 3) (spent := c + 12) (by
      have advanced := Forward.step_push (r := ⟨0x234f, ctx, s3⟩)
        (dec_push hc (bs := [0x24, 0xc2]) (hb := by decide) (nextAt_trie (pc := 0x234f) (by decide +kernel)))
        (by decide) (by change 3 ≤ s3.machine.gasLeft; rw [h3.gas]; omega) (by dsimp only; rw [h3.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h3.stack] at advanced
      exact advanced)
    (by omega) (by omega) fun s4 h4 reply4 => ?_
  refine replyWordStep h4 reply4 (post := 0xa0 :: 0x1 :: 0x48c89491 :: S)
    (cost := 10) (spent := c + 22) (by
      exact Forward.step_jumpi_fall (r := ⟨0x2352, ctx, s4⟩) (dec_jump hc (jumpAt_trie (pc := 0x2352) (by decide +kernel))) h4.stack (by change 10 ≤ s4.machine.gasLeft; rw [h4.gas]; omega))
    (by omega) (by omega) fun s5 h5 reply5 => ?_
  refine replyWordStep h5 reply5 (post := 0x0 :: 0xa0 :: 0x1 :: 0x48c89491 :: S)
    (cost := 2) (spent := c + 24) (by
      have advanced := Forward.step_push0 (r := ⟨0x2353, ctx, s5⟩) (dec_push hc (bs := []) (hb := by decide) (nextAt_trie (pc := 0x2353) (by decide +kernel)))
        (forks_opcodes _ fork).1 (by change 2 ≤ s5.machine.gasLeft; rw [h5.gas]; omega) (by dsimp only; rw [h5.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h5.stack] at advanced
      exact advanced)
    (by omega) (by omega) fun s6 h6 reply6 => ?_
  refine replyWordStep h6 reply6 (post := 0x1 :: 0xa0 :: 0x0 :: 0x48c89491 :: S)
    (cost := 3) (spent := c + 27) (by
      exact Forward.step_swap (r := ⟨0x2354, ctx, s6⟩) (n := 1) (dec_plain hc (nextAt_trie (pc := 0x2354) (by decide +kernel)))
        (by dsimp only; rw [h6.stack]; rfl) (by change 3 ≤ s6.machine.gasLeft; rw [h6.gas]; omega))
    (by omega) (by omega) fun s7 h7 reply7 => ?_
  refine replyWordStep h7 reply7 (post := 0x241a :: 0x1 :: 0xa0 :: 0x0 :: 0x48c89491 :: S)
    (cost := 3) (spent := c + 30) (by
      have advanced := Forward.step_push (r := ⟨0x2355, ctx, s7⟩)
        (dec_push hc (bs := [0x24, 0x1a]) (hb := by decide) (nextAt_trie (pc := 0x2355) (by decide +kernel)))
        (by decide) (by change 3 ≤ s7.machine.gasLeft; rw [h7.gas]; omega) (by dsimp only; rw [h7.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h7.stack] at advanced
      exact advanced)
    (by omega) (by omega) fun s8 h8 reply8 => ?_
  refine replyWordStep h8 reply8 (post := 0xa0 :: 0x0 :: 0x48c89491 :: S)
    (cost := 10) (spent := c + 40) (by
      exact Forward.step_jumpi_taken (r := ⟨0x2358, ctx, s8⟩) (dec_jump hc (jumpAt_trie (pc := 0x2358) (by decide +kernel))) h8.stack
        (by decide) (jumpable_of hc (by decide +kernel)) (by change 10 ≤ s8.machine.gasLeft; rw [h8.gas]; omega))
    (by omega) (by omega) fun s9 h9 reply9 => ?_
  refine replyWordStep h9 reply9 (post := 0xa0 :: 0x0 :: 0x48c89491 :: S)
    (cost := 1) (spent := c + 41) (by
      have advanced := Forward.step_jumpdest (r := ⟨0x241a, ctx, s9⟩) (dec_jump hc (jumpAt_trie (pc := 0x241a) (by decide +kernel))) (by change 1 ≤ s9.machine.gasLeft; rw [h9.gas]; omega)
      dsimp only at advanced
      rw [h9.stack] at advanced
      exact advanced)
    (by omega) (by omega) fun s10 h10 reply10 => ?_
  refine replyWordStep h10 reply10 (post := 0x0 :: 0xa0 :: 0x48c89491 :: S)
    (cost := 3) (spent := c + 44) (by
      exact Forward.step_swap (r := ⟨0x241b, ctx, s10⟩) (n := 0) (dec_plain hc (nextAt_trie (pc := 0x241b) (by decide +kernel)))
        (by dsimp only; rw [h10.stack]; rfl) (by change 3 ≤ s10.machine.gasLeft; rw [h10.gas]; omega))
    (by omega) (by omega) fun s11 h11 reply11 => ?_
  refine replyWordStep h11 reply11 (post := 0xa0 :: 0x48c89491 :: S)
    (cost := 2) (spent := c + 46) (by
      exact Forward.step_pop (r := ⟨0x241c, ctx, s11⟩) (dec_plain hc (nextAt_trie (pc := 0x241c) (by decide +kernel))) h11.stack (by change 2 ≤ s11.machine.gasLeft; rw [h11.gas]; omega))
    (by omega) (by omega) fun s12 h12 reply12 => ?_
  refine replyWordStep h12 reply12 (post := 0x40 :: 0xa0 :: 0x48c89491 :: S)
    (cost := 2) (spent := c + 48) (by
      have advanced := Forward.step_context (r := ⟨0x241d, ctx, s12⟩) (op := .returndatasize) rfl (dec_plain hc (nextAt_trie (pc := 0x241d) (by decide +kernel)))
        (by change 2 ≤ s12.machine.gasLeft; rw [h12.gas]; omega) (by dsimp only; rw [h12.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [reply12, replySize, h12.stack] at advanced
      exact advanced)
    (by omega) (by omega) fun s13 h13 reply13 => ?_
  refine replyWordStep h13 reply13 (post := 0x40 :: 0x40 :: 0xa0 :: 0x48c89491 :: S)
    (cost := 3) (spent := c + 51) (by
      have advanced := Forward.step_dup (r := ⟨0x241e, ctx, s13⟩) (n := 0) (dec_plain hc (nextAt_trie (pc := 0x241e) (by decide +kernel)))
        (by dsimp only; rw [h13.stack]; rfl) (by change 3 ≤ s13.machine.gasLeft; rw [h13.gas]; omega) (by dsimp only; rw [h13.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h13.stack] at advanced
      exact advanced)
    (by omega) (by omega) fun s14 h14 reply14 => ?_
  refine replyWordStep h14 reply14 (post := 0x0 :: 0x40 :: 0x40 :: 0xa0 :: 0x48c89491 :: S)
    (cost := 2) (spent := c + 53) (by
      have advanced := Forward.step_push0 (r := ⟨0x241f, ctx, s14⟩) (dec_push hc (bs := []) (hb := by decide) (nextAt_trie (pc := 0x241f) (by decide +kernel)))
        (forks_opcodes _ fork).1 (by change 2 ≤ s14.machine.gasLeft; rw [h14.gas]; omega) (by dsimp only; rw [h14.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h14.stack] at advanced
      exact advanced)
    (by omega) (by omega) fun s15 h15 reply15 => ?_
  refine replyWordStep h15 reply15 (post := 0xa0 :: 0x0 :: 0x40 :: 0x40 :: 0xa0 :: 0x48c89491 :: S)
    (cost := 3) (spent := c + 56) (by
      have advanced := Forward.step_dup (r := ⟨0x2420, ctx, s15⟩) (n := 3) (dec_plain hc (nextAt_trie (pc := 0x2420) (by decide +kernel)))
        (by dsimp only; rw [h15.stack]; rfl) (by change 3 ≤ s15.machine.gasLeft; rw [h15.gas]; omega) (by dsimp only; rw [h15.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h15.stack] at advanced
      exact advanced)
    (by omega) (by omega) fun s16 h16 reply16 => ?_
  exact Reach.here ⟨rfl, rfl, h16, reply16⟩

private abbrev emptyReply : Bytes := (0x20 : U256).toBytes ++ (0 : U256).toBytes

private theorem emptyReply_words (m : Memory) (i : Nat) :
    (m.write i emptyReply).wordAt i = 0x20 ∧
      (m.write i emptyReply).wordAt (i + 32) = 0 := by
  let written := m.write i emptyReply
  have whole : (written.read i 64).1 = emptyReply := Memory.read_write_exact m i emptyReply
  have split := congrArg (List.take 32) whole
  rw [show (64 : Nat) = 32 + 32 by decide, Memory.read_append,
    List.take_left' (Memory.read_length written i 32)] at split
  have first : (written.read i 32).1 = (0x20 : U256).toBytes :=
    split.trans (by decide +kernel)
  have second := Memory.read_write_drop m i 32 emptyReply (by decide)
  change (written.read (i + 32) 32).1 = emptyReply.drop 32 at second
  refine ⟨?_, ?_⟩
  · change Bytes.toU256 (written.read i 32).1 = 0x20
    rw [first, U256.toU256_toBytes]
  · change Bytes.toU256 (written.read (i + 32) 32).1 = 0
    rw [second]
    decide +kernel

private theorem unlock_replyAllocate {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h65 : Sh W s (0x40 :: 0xa0 :: 0x48c89491 :: S) m G (c + 65))
    (paid : m.size = 864) (gas : c + 158 ≤ G) (room : S.length + 20 < 1024)
    (k : ∀ t, Sh W t (0x40 :: 0xa0 :: 0x48c89491 :: S)
      (m.write 0x40 (0xe0 : U256).toBytes) G (c + 158) → Reach ⟨0x242b, ctx, t⟩ P) :
    Reach ⟨0x2422, ctx, s⟩ P := by
  refine h65.push hc (pc := 0x2422) [0x24, 0x2b] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x242b (c + 68) rfl (by omega) fun _ h68 => ?_
  refine h68.dup hc (pc := 0x2425) 1 (v := 0x40) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 71) (by omega) fun _ h71 => ?_
  refine h71.dup hc (pc := 0x2426) 3 (v := 0xa0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 74) (by omega) fun _ h74 => ?_
  refine h74.push hc (pc := 0x2427) [0x2e, 0x2e] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x2e2e (c + 77) rfl (by omega) fun _ h77 => ?_
  refine h77.jump hc (pc := 0x242a) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    0x2e2e (c + 85) rfl (by omega) fun _ h85 => ?_
  refine h85.jumpdest hc (pc := 0x2e2e) (jumpAt_trie (by decide +kernel)) (by omega) (c + 86) (by omega) fun _ h86 => ?_
  refine h86.swap hc (pc := 0x2e2f) 0 (S' := 0x40 :: 0xa0 :: 0x242b :: 0x40 :: 0xa0 :: 0x48c89491 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 89) (by omega) fun _ h89 => ?_
  refine h89.push hc (pc := 0x2e30) [0x1f] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1f (c + 92) rfl (by omega) fun _ h92 => ?_
  refine h92.push hc (pc := 0x2e32) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 (c + 95) rfl (by omega) fun _ h95 => ?_
  refine h95.swap hc (pc := 0x2e53) 1 (S' := 0x40 :: 0x1f :: 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 :: 0xa0 :: 0x242b :: 0x40 :: 0xa0 :: 0x48c89491 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 98) (by omega) fun _ h98 => ?_
  refine h98.bin hc (pc := 0x2e54) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x5f (by decide +kernel) (c + 101) (by omega) fun _ h101 => ?_
  refine h101.bin hc (pc := 0x2e55) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x40 (by decide +kernel) (c + 104) (by omega) fun _ h104 => ?_
  refine h104.dup hc (pc := 0x2e56) 1 (v := 0xa0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 107) (by omega) fun _ h107 => ?_
  refine h107.bin hc (pc := 0x2e57) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0xe0 (by decide +kernel) (c + 110) (by omega) fun _ h110 => ?_
  refine h110.swap hc (pc := 0x2e58) 0 (S' := 0xa0 :: 0xe0 :: 0x242b :: 0x40 :: 0xa0 :: 0x48c89491 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 113) (by omega) fun _ h113 => ?_
  refine h113.dup hc (pc := 0x2e59) 1 (v := 0xe0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 116) (by omega) fun _ h116 => ?_
  refine h116.bin hc (pc := 0x2e5a) (op := .lt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 119) (by omega) fun _ h119 => ?_
  refine h119.push hc (pc := 0x2e5b) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xffffffffffffffff (c + 122) rfl (by omega) fun _ h122 => ?_
  refine h122.dup hc (pc := 0x2e64) 2 (v := 0xe0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 125) (by omega) fun _ h125 => ?_
  refine h125.bin hc (pc := 0x2e65) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 128) (by omega) fun _ h128 => ?_
  refine h128.bin hc (pc := 0x2e66) (op := .or) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 131) (by omega) fun _ h131 => ?_
  refine h131.push hc (pc := 0x2e67) [0x1e, 0xb1] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1eb1 (c + 134) rfl (by omega) fun _ h134 => ?_
  refine h134.jumpi_fall hc (pc := 0x2e6a) (jumpAt_trie (by decide +kernel)) (by omega) (c + 144) (by omega) fun _ h144 => ?_
  refine h144.push hc (pc := 0x2e6b) [0x40] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x40 (c + 147) rfl (by omega) fun _ h147 => ?_
  have cost_2e6d : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses m.size [(0x40, 32)]) -
        calculateMemoryGasCost m.size) = 3 := by
    rw [paid]
    decide
  refine h147.mstore hc (pc := 0x2e6d) (nextAt_trie (by decide +kernel)) (k := 3) cost_2e6d (by omega) (c + 150) (by omega) fun _ h150 => ?_
  refine h150.jump hc (pc := 0x2e6e) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    0x242b (c + 158) rfl (by omega) fun _ h158 => ?_
  exact k _ h158

private theorem unlock_replyDecode {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h158 : Sh W s (0x40 :: 0xa0 :: 0x48c89491 :: S) m G (c + 158))
    (paid : m.size = 864) (free : m.wordAt 0x40 = 0xe0)
    (offset : m.wordAt 0xa0 = 0x20) (length : m.wordAt 0xc0 = 0)
    (gas : c + 412 ≤ G) (room : S.length + 20 < 1024)
    (k : ∀ t, Sh W t (0xe0 :: 0xc0 :: 0 :: 0xe0 :: 0x48c89491 :: S)
      (m.write 0x40 (0x100 : U256).toBytes) G (c + 412) → Reach ⟨0x249e, ctx, t⟩ P) :
    Reach ⟨0x242b, ctx, s⟩ P := by
  refine h158.jumpdest hc (pc := 0x242b) (jumpAt_trie (by decide +kernel)) (by omega) (c + 159) (by omega) fun _ h159 => ?_
  refine h159.dup hc (pc := 0x242c) 1 (v := 0xa0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 162) (by omega) fun _ h162 => ?_
  refine h162.bin hc (pc := 0x242d) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0xe0 (by decide +kernel) (c + 165) (by omega) fun _ h165 => ?_
  refine h165.swap hc (pc := 0x242e) 0 (S' := 0xa0 :: 0xe0 :: 0x48c89491 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 168) (by omega) fun _ h168 => ?_
  refine h168.push hc (pc := 0x242f) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x20 (c + 171) rfl (by omega) fun _ h171 => ?_
  refine h171.dup hc (pc := 0x2431) 1 (v := 0xa0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 174) (by omega) fun _ h174 => ?_
  refine h174.dup hc (pc := 0x2432) 3 (v := 0xe0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 177) (by omega) fun _ h177 => ?_
  refine h177.bin hc (pc := 0x2433) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x40 (by decide +kernel) (c + 180) (by omega) fun _ h180 => ?_
  refine h180.bin hc (pc := 0x2434) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 183) (by omega) fun _ h183 => ?_
  refine h183.push hc (pc := 0x2435) [0x03, 0x30] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x330 (c + 186) rfl (by omega) fun _ h186 => ?_
  refine h186.jumpi_fall hc (pc := 0x2438) (jumpAt_trie (by decide +kernel)) (by omega) (c + 196) (by omega) fun _ h196 => ?_
  refine h196.dup hc (pc := 0x2439) 0 (v := 0xa0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 199) (by omega) fun _ h199 => ?_
  have inside_243a : memorySizeAfterAccess m.size 0xa0 32 = m.size := by
    rw [paid]
    decide
  refine h199.mload hc (pc := 0x243a) (nextAt_trie (by decide +kernel)) inside_243a
    (by omega) (by simp only [List.length_cons]; omega) 0x20 offset (c + 202) (by omega) fun _ h202 => ?_
  refine h202.swap hc (pc := 0x243b) 0 (S' := 0xa0 :: 0x20 :: 0xe0 :: 0x48c89491 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 205) (by omega) fun _ h205 => ?_
  refine h205.push hc (pc := 0x243c) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xffffffffffffffff (c + 208) rfl (by omega) fun _ h208 => ?_
  refine h208.dup hc (pc := 0x2445) 2 (v := 0x20) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 211) (by omega) fun _ h211 => ?_
  refine h211.bin hc (pc := 0x2446) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 214) (by omega) fun _ h214 => ?_
  refine h214.push hc (pc := 0x2447) [0x03, 0x30] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x330 (c + 217) rfl (by omega) fun _ h217 => ?_
  refine h217.jumpi_fall hc (pc := 0x244a) (jumpAt_trie (by decide +kernel)) (by omega) (c + 227) (by omega) fun _ h227 => ?_
  refine h227.bin hc (pc := 0x244b) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0xc0 (by decide +kernel) (c + 230) (by omega) fun _ h230 => ?_
  refine h230.dup hc (pc := 0x244c) 1 (v := 0xe0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 233) (by omega) fun _ h233 => ?_
  refine h233.push hc (pc := 0x244d) [0x1f] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1f (c + 236) rfl (by omega) fun _ h236 => ?_
  refine h236.dup hc (pc := 0x244f) 2 (v := 0xc0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 239) (by omega) fun _ h239 => ?_
  refine h239.bin hc (pc := 0x2450) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0xdf (by decide +kernel) (c + 242) (by omega) fun _ h242 => ?_
  refine h242.bin hc (pc := 0x2451) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x1 (by decide +kernel) (c + 245) (by omega) fun _ h245 => ?_
  refine h245.un hc (pc := 0x2452) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 248) (by omega) fun _ h248 => ?_
  refine h248.push hc (pc := 0x2453) [0x03, 0x30] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x330 (c + 251) rfl (by omega) fun _ h251 => ?_
  refine h251.jumpi_fall hc (pc := 0x2456) (jumpAt_trie (by decide +kernel)) (by omega) (c + 261) (by omega) fun _ h261 => ?_
  refine h261.dup hc (pc := 0x2457) 0 (v := 0xc0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 264) (by omega) fun _ h264 => ?_
  have inside_2458 : memorySizeAfterAccess m.size 0xc0 32 = m.size := by
    rw [paid]
    decide
  refine h264.mload hc (pc := 0x2458) (nextAt_trie (by decide +kernel)) inside_2458
    (by omega) (by simp only [List.length_cons]; omega) 0x0 length (c + 267) (by omega) fun _ h267 => ?_
  refine h267.swap hc (pc := 0x2459) 0 (S' := 0xc0 :: 0x0 :: 0xe0 :: 0x48c89491 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 270) (by omega) fun _ h270 => ?_
  refine h270.push hc (pc := 0x245a) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xffffffffffffffff (c + 273) rfl (by omega) fun _ h273 => ?_
  refine h273.dup hc (pc := 0x2463) 2 (v := 0x0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 276) (by omega) fun _ h276 => ?_
  refine h276.bin hc (pc := 0x2464) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 279) (by omega) fun _ h279 => ?_
  refine h279.push hc (pc := 0x2465) [0x1e, 0xb1] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1eb1 (c + 282) rfl (by omega) fun _ h282 => ?_
  refine h282.jumpi_fall hc (pc := 0x2468) (jumpAt_trie (by decide +kernel)) (by omega) (c + 292) (by omega) fun _ h292 => ?_
  refine h292.push hc (pc := 0x2469) [0x40] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x40 (c + 295) rfl (by omega) fun _ h295 => ?_
  have inside_246b : memorySizeAfterAccess m.size 0x40 32 = m.size := by
    rw [paid]
    decide
  refine h295.mload hc (pc := 0x246b) (nextAt_trie (by decide +kernel)) inside_246b
    (by omega) (by simp only [List.length_cons]; omega) 0xe0 free (c + 298) (by omega) fun _ h298 => ?_
  refine h298.swap hc (pc := 0x246c) 2 (S' := 0xe0 :: 0xc0 :: 0x0 :: 0xe0 :: 0x48c89491 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 301) (by omega) fun _ h301 => ?_
  refine h301.push hc (pc := 0x246d) [0x24, 0x9e] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x249e (c + 304) rfl (by omega) fun _ h304 => ?_
  refine h304.push hc (pc := 0x2470) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x20 (c + 307) rfl (by omega) fun _ h307 => ?_
  refine h307.push hc (pc := 0x2472) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 (c + 310) rfl (by omega) fun _ h310 => ?_
  refine h310.push hc (pc := 0x2493) [0x1f] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1f (c + 313) rfl (by omega) fun _ h313 => ?_
  refine h313.dup hc (pc := 0x2495) 6 (v := 0x0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 316) (by omega) fun _ h316 => ?_
  refine h316.bin hc (pc := 0x2496) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x1f (by decide +kernel) (c + 319) (by omega) fun _ h319 => ?_
  refine h319.bin hc (pc := 0x2497) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 322) (by omega) fun _ h322 => ?_
  refine h322.bin hc (pc := 0x2498) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x20 (by decide +kernel) (c + 325) (by omega) fun _ h325 => ?_
  refine h325.dup hc (pc := 0x2499) 5 (v := 0xe0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 328) (by omega) fun _ h328 => ?_
  refine h328.push hc (pc := 0x249a) [0x2e, 0x2e] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x2e2e (c + 331) rfl (by omega) fun _ h331 => ?_
  refine h331.jump hc (pc := 0x249d) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    0x2e2e (c + 339) rfl (by omega) fun _ h339 => ?_
  refine h339.jumpdest hc (pc := 0x2e2e) (jumpAt_trie (by decide +kernel)) (by omega) (c + 340) (by omega) fun _ h340 => ?_
  refine h340.swap hc (pc := 0x2e2f) 0 (S' := 0x20 :: 0xe0 :: 0x249e :: 0xe0 :: 0xc0 :: 0x0 :: 0xe0 :: 0x48c89491 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 343) (by omega) fun _ h343 => ?_
  refine h343.push hc (pc := 0x2e30) [0x1f] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1f (c + 346) rfl (by omega) fun _ h346 => ?_
  refine h346.push hc (pc := 0x2e32) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 (c + 349) rfl (by omega) fun _ h349 => ?_
  refine h349.swap hc (pc := 0x2e53) 1 (S' := 0x20 :: 0x1f :: 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 :: 0xe0 :: 0x249e :: 0xe0 :: 0xc0 :: 0x0 :: 0xe0 :: 0x48c89491 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 352) (by omega) fun _ h352 => ?_
  refine h352.bin hc (pc := 0x2e54) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x3f (by decide +kernel) (c + 355) (by omega) fun _ h355 => ?_
  refine h355.bin hc (pc := 0x2e55) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x20 (by decide +kernel) (c + 358) (by omega) fun _ h358 => ?_
  refine h358.dup hc (pc := 0x2e56) 1 (v := 0xe0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 361) (by omega) fun _ h361 => ?_
  refine h361.bin hc (pc := 0x2e57) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x100 (by decide +kernel) (c + 364) (by omega) fun _ h364 => ?_
  refine h364.swap hc (pc := 0x2e58) 0 (S' := 0xe0 :: 0x100 :: 0x249e :: 0xe0 :: 0xc0 :: 0x0 :: 0xe0 :: 0x48c89491 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 367) (by omega) fun _ h367 => ?_
  refine h367.dup hc (pc := 0x2e59) 1 (v := 0x100) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 370) (by omega) fun _ h370 => ?_
  refine h370.bin hc (pc := 0x2e5a) (op := .lt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 373) (by omega) fun _ h373 => ?_
  refine h373.push hc (pc := 0x2e5b) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xffffffffffffffff (c + 376) rfl (by omega) fun _ h376 => ?_
  refine h376.dup hc (pc := 0x2e64) 2 (v := 0x100) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 379) (by omega) fun _ h379 => ?_
  refine h379.bin hc (pc := 0x2e65) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 382) (by omega) fun _ h382 => ?_
  refine h382.bin hc (pc := 0x2e66) (op := .or) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 385) (by omega) fun _ h385 => ?_
  refine h385.push hc (pc := 0x2e67) [0x1e, 0xb1] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1eb1 (c + 388) rfl (by omega) fun _ h388 => ?_
  refine h388.jumpi_fall hc (pc := 0x2e6a) (jumpAt_trie (by decide +kernel)) (by omega) (c + 398) (by omega) fun _ h398 => ?_
  refine h398.push hc (pc := 0x2e6b) [0x40] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x40 (c + 401) rfl (by omega) fun _ h401 => ?_
  have cost_2e6d : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses m.size [(0x40, 32)]) -
        calculateMemoryGasCost m.size) = 3 := by
    rw [paid]
    decide
  refine h401.mstore hc (pc := 0x2e6d) (nextAt_trie (by decide +kernel)) (k := 3) cost_2e6d (by omega) (c + 404) (by omega) fun _ h404 => ?_
  refine h404.jump hc (pc := 0x2e6e) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    0x249e (c + 412) rfl (by omega) fun _ h412 => ?_
  exact k _ h412

private theorem unlock_replyCount {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h412 : Sh W s (0xe0 :: 0xc0 :: 0 :: 0xe0 :: 0x48c89491 :: S) m G (c + 412))
    (paid : m.size = 864)
    (countZero : (W.transientStorage.getD ctx.recipient .empty).get countSlotU256 = 0)
    (gas : c + 630 ≤ G) (room : S.length + 20 < 1024)
    (k : ∀ t, Sh W t (0xe0 :: 0x48c89491 :: S)
      ((m.write 0xe0 (0 : U256).toBytes).write 0x100 (0 : U256).toBytes) G (c + 630) →
      Reach ⟨0x2381, ctx, t⟩ P) :
    Reach ⟨0x249e, ctx, s⟩ P := by
  have pushEnabled := (forks_opcodes _ fork).1
  have copyEnabled : ctx.block.rules.opcodes.mcopy = true := fork.mcopy
  have transientEnabled : ctx.block.rules.opcodes.transient = true := fork.transient
  refine h412.jumpdest hc (pc := 0x249e) (jumpAt_trie (by decide +kernel)) (by omega) (c + 413) (by omega) fun _ h413 => ?_
  refine h413.dup hc (pc := 0x249f) 2 (v := 0x0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 416) (by omega) fun _ h416 => ?_
  refine h416.dup hc (pc := 0x24a0) 4 (v := 0xe0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 419) (by omega) fun _ h419 => ?_
  have cost_24a1 : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses m.size [(0xe0, 32)]) -
        calculateMemoryGasCost m.size) = 3 := by
    rw [paid]
    decide
  let m1 := m.write 0xe0 (0 : U256).toBytes
  have paid1 : m1.size = 864 :=
    size_write_of_inside paid (by decide) _ _ (by decide)
  refine h419.mstore hc (pc := 0x24a1) (nextAt_trie (by decide +kernel)) (k := 3) cost_24a1 (by omega) (c + 422) (by omega) fun _ h422 => ?_
  refine h422.push hc (pc := 0x24a2) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x20 (c + 425) rfl (by omega) fun _ h425 => ?_
  refine h425.dup hc (pc := 0x24a4) 3 (v := 0x0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 428) (by omega) fun _ h428 => ?_
  refine h428.dup hc (pc := 0x24a5) 3 (v := 0xc0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 431) (by omega) fun _ h431 => ?_
  refine h431.bin hc (pc := 0x24a6) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0xc0 (by decide +kernel) (c + 434) (by omega) fun _ h434 => ?_
  refine h434.bin hc (pc := 0x24a7) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0xe0 (by decide +kernel) (c + 437) (by omega) fun _ h437 => ?_
  refine h437.bin hc (pc := 0x24a8) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 440) (by omega) fun _ h440 => ?_
  refine h440.push hc (pc := 0x24a9) [0x03, 0x30] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x330 (c + 443) rfl (by omega) fun _ h443 => ?_
  refine h443.jumpi_fall hc (pc := 0x24ac) (jumpAt_trie (by decide +kernel)) (by omega) (c + 453) (by omega) fun _ h453 => ?_
  refine h453.dup hc (pc := 0x24ad) 1 (v := 0x0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 456) (by omega) fun _ h456 => ?_
  refine h456.push0 hc (pc := 0x24ae) (by decide) (nextAt_trie (by decide +kernel)) pushEnabled (by omega)
    (by simp only [List.length_cons]; omega) (c + 458) (by omega) fun _ h458 => ?_
  refine h458.swap hc (pc := 0x24af) 2 (S' := 0x0 :: 0x0 :: 0xc0 :: 0x0 :: 0xe0 :: 0x48c89491 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 461) (by omega) fun _ h461 => ?_
  refine h461.push hc (pc := 0x24b0) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x20 (c + 464) rfl (by omega) fun _ h464 => ?_
  refine h464.dup hc (pc := 0x24b2) 0 (v := 0x20) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 467) (by omega) fun _ h467 => ?_
  refine h467.swap hc (pc := 0x24b3) 3 (S' := 0xc0 :: 0x20 :: 0x0 :: 0x0 :: 0x20 :: 0x0 :: 0xe0 :: 0x48c89491 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 470) (by omega) fun _ h470 => ?_
  refine h470.bin hc (pc := 0x24b4) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0xe0 (by decide +kernel) (c + 473) (by omega) fun _ h473 => ?_
  refine h473.dup hc (pc := 0x24b5) 3 (v := 0x20) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 476) (by omega) fun _ h476 => ?_
  refine h476.dup hc (pc := 0x24b6) 6 (v := 0xe0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 479) (by omega) fun _ h479 => ?_
  refine h479.bin hc (pc := 0x24b7) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x100 (by decide +kernel) (c + 482) (by omega) fun _ h482 => ?_
  refine h482.mcopyEmpty (pc := 0x24b8) (c' := c + 485)
    (dec_plain hc (nextAt_trie (by decide +kernel))) copyEnabled (by omega) (by omega) fun _ h485 => ?_
  refine h485.dup hc (pc := 0x24b9) 3 (v := 0xe0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 488) (by omega) fun _ h488 => ?_
  refine h488.bin hc (pc := 0x24ba) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0xe0 (by decide +kernel) (c + 491) (by omega) fun _ h491 => ?_
  refine h491.bin hc (pc := 0x24bb) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x100 (by decide +kernel) (c + 494) (by omega) fun _ h494 => ?_
  have cost_24bc : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses m1.size [(0x100, 32)]) -
        calculateMemoryGasCost m1.size) = 3 := by
    rw [paid1]
    decide
  refine h494.mstore hc (pc := 0x24bc) (nextAt_trie (by decide +kernel)) (k := 3) cost_24bc (by omega) (c + 497) (by omega) fun _ h497 => ?_
  refine h497.dup hc (pc := 0x24bd) 1 (v := 0x48c89491) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 500) (by omega) fun _ h500 => ?_
  refine h500.push hc (pc := 0x24be) [0x23, 0x59] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x2359 (c + 503) rfl (by omega) fun _ h503 => ?_
  refine h503.jump hc (pc := 0x24c1) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    0x2359 (c + 511) rfl (by omega) fun _ h511 => ?_
  refine h511.jumpdest hc (pc := 0x2359) (jumpAt_trie (by decide +kernel)) (by omega) (c + 512) (by omega) fun _ h512 => ?_
  refine h512.pop hc (pc := 0x235a) (nextAt_trie (by decide +kernel)) (by omega) (c + 514) (by omega) fun _ h514 => ?_
  refine h514.push hc (pc := 0x235b) [0x7d, 0x4b, 0x31, 0x64, 0xc6, 0xe4, 0x5b, 0x97, 0xe7, 0xd8, 0x7b, 0x71, 0x25, 0xa4, 0x4c, 0x58, 0x28, 0xd0, 0x05, 0xaf, 0x88, 0xf9, 0xd7, 0x51, 0xcf, 0xd7, 0x87, 0x29, 0xc5, 0xd9, 0x9a, 0x0b] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x7d4b3164c6e45b97e7d87b7125a44c5828d005af88f9d751cfd78729c5d99a0b (c + 517) rfl (by omega) fun _ h517 => ?_
  refine h517.tload hc (pc := 0x237c) (nextAt_trie (by decide +kernel)) transientEnabled
    (by omega) (by simp only [List.length_cons]; omega) (c + 617) (by omega) fun _ actual => ?_
  have h617 := actual.top_eq countZero
  refine h617.push hc (pc := 0x237d) [0x23, 0xf2] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x23f2 (c + 620) rfl (by omega) fun _ h620 => ?_
  refine h620.jumpi_fall hc (pc := 0x2380) (jumpAt_trie (by decide +kernel)) (by omega) (c + 630) (by omega) fun _ h630 => ?_
  exact k _ h630

private theorem unlock_replyEncode {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (notStatic : ctx.isStatic = false)
    (h630 : Sh W s (0xe0 :: 0x48c89491 :: S) m G (c + 630))
    (paid : m.size = 864) (free : m.wordAt 0x40 = 0x100) (empty : m.wordAt 0xe0 = 0)
    (gas : c + 860 ≤ G) (room : S.length + 20 < 1024)
    (k : ∀ t, let encoded := (((m.write 0x100 (0x20 : U256).toBytes).write
        0x120 (0 : U256).toBytes).write 0x140 (0 : U256).toBytes)
      Sh (tstoreWorld W ctx.recipient unlockKey 0) t
        (0x100 :: 0x40 :: 0x48c89491 :: S) encoded G (c + 860) →
      encoded.size = 864 → encoded.wordAt 0x100 = 0x20 → encoded.wordAt 0x120 = 0 →
      Reach ⟨0x23f1, ctx, t⟩ P) :
    Reach ⟨0x2381, ctx, s⟩ P := by
  have pushEnabled := (forks_opcodes _ fork).1
  have copyEnabled : ctx.block.rules.opcodes.mcopy = true := fork.mcopy
  have transientEnabled : ctx.block.rules.opcodes.transient = true := fork.transient
  refine h630.push hc (pc := 0x2381) [0x40] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x40 (c + 633) rfl (by omega) fun _ h633 => ?_
  refine h633.push hc (pc := 0x2383) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x20 (c + 636) rfl (by omega) fun _ h636 => ?_
  refine h636.swap hc (pc := 0x2385) 1 (S' := 0xe0 :: 0x40 :: 0x20 :: 0x48c89491 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 639) (by omega) fun _ h639 => ?_
  refine h639.push0 hc (pc := 0x2386) (by decide) (nextAt_trie (by decide +kernel)) pushEnabled (by omega)
    (by simp only [List.length_cons]; omega) (c + 641) (by omega) fun _ h641 => ?_
  refine h641.push hc (pc := 0x2387) [0xc0, 0x90, 0xfc, 0x46, 0x83, 0x62, 0x4c, 0xfc, 0x38, 0x84, 0xe9, 0xd8, 0xde, 0x5e, 0xca, 0x13, 0x2f, 0x2d, 0x0e, 0xc0, 0x62, 0xaf, 0xf7, 0x5d, 0x43, 0xc0, 0x46, 0x5d, 0x5c, 0xee, 0xab, 0x23] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xc090fc4683624cfc3884e9d8de5eca132f2d0ec062aff75d43c0465d5ceeab23 (c + 644) rfl (by omega) fun _ h644 => ?_
  refine h644.tstore hc (pc := 0x23a8) (nextAt_trie (by decide +kernel)) transientEnabled notStatic
    (by omega) (c + 744) (by omega) fun _ h744 => ?_
  refine h744.push hc (pc := 0x23a9) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 (c + 747) rfl (by omega) fun _ h747 => ?_
  refine h747.push hc (pc := 0x23ca) [0x1f] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1f (c + 750) rfl (by omega) fun _ h750 => ?_
  refine h750.dup hc (pc := 0x23cc) 3 (v := 0x40) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 753) (by omega) fun _ h753 => ?_
  have inside_23cd : memorySizeAfterAccess m.size 0x40 32 = m.size := by
    rw [paid]
    decide
  refine h753.mload hc (pc := 0x23cd) (nextAt_trie (by decide +kernel)) inside_23cd
    (by omega) (by simp only [List.length_cons]; omega) 0x100 free (c + 756) (by omega) fun _ h756 => ?_
  refine h756.swap hc (pc := 0x23ce) 4 (S' := 0x20 :: 0x1f :: 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 :: 0xe0 :: 0x40 :: 0x100 :: 0x48c89491 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 759) (by omega) fun _ h759 => ?_
  refine h759.dup hc (pc := 0x23cf) 5 (v := 0x100) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 762) (by omega) fun _ h762 => ?_
  refine h762.swap hc (pc := 0x23d0) 3 (S' := 0xe0 :: 0x20 :: 0x1f :: 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 :: 0x100 :: 0x40 :: 0x100 :: 0x48c89491 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 765) (by omega) fun _ h765 => ?_
  refine h765.dup hc (pc := 0x23d1) 1 (v := 0x20) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 768) (by omega) fun _ h768 => ?_
  refine h768.dup hc (pc := 0x23d2) 5 (v := 0x100) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 771) (by omega) fun _ h771 => ?_
  have cost_23d3 : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses m.size [(0x100, 32)]) -
        calculateMemoryGasCost m.size) = 3 := by
    rw [paid]
    decide
  let m1 := m.write 0x100 (0x20 : U256).toBytes
  have paid1 : m1.size = 864 :=
    size_write_of_inside paid (by decide) _ _ (by decide)
  refine h771.mstore hc (pc := 0x23d3) (nextAt_trie (by decide +kernel)) (k := 3) cost_23d3 (by omega) (c + 774) (by omega) fun _ h774 => ?_
  refine h774.dup hc (pc := 0x23d4) 0 (v := 0xe0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 777) (by omega) fun _ h777 => ?_
  have word_23d5 : m1.wordAt 0xe0 = 0 := by
    rw [Memory.wordAt_write_disjoint m 0xe0 0x100 _ (Or.inr (by decide))]
    exact empty
  have inside_23d5 : memorySizeAfterAccess m1.size 0xe0 32 = m1.size := by
    rw [paid1]
    decide
  refine h777.mload hc (pc := 0x23d5) (nextAt_trie (by decide +kernel)) inside_23d5
    (by omega) (by simp only [List.length_cons]; omega) 0x0 word_23d5 (c + 780) (by omega) fun _ h780 => ?_
  refine h780.swap hc (pc := 0x23d6) 1 (S' := 0x20 :: 0xe0 :: 0x0 :: 0x1f :: 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 :: 0x100 :: 0x40 :: 0x100 :: 0x48c89491 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 783) (by omega) fun _ h783 => ?_
  refine h783.dup hc (pc := 0x23d7) 2 (v := 0x0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 786) (by omega) fun _ h786 => ?_
  refine h786.swap hc (pc := 0x23d8) 1 (S' := 0xe0 :: 0x20 :: 0x0 :: 0x0 :: 0x1f :: 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 :: 0x100 :: 0x40 :: 0x100 :: 0x48c89491 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 789) (by omega) fun _ h789 => ?_
  refine h789.dup hc (pc := 0x23d9) 2 (v := 0x0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 792) (by omega) fun _ h792 => ?_
  refine h792.dup hc (pc := 0x23da) 2 (v := 0x20) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 795) (by omega) fun _ h795 => ?_
  refine h795.dup hc (pc := 0x23db) 8 (v := 0x100) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 798) (by omega) fun _ h798 => ?_
  refine h798.bin hc (pc := 0x23dc) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x120 (by decide +kernel) (c + 801) (by omega) fun _ h801 => ?_
  have cost_23dd : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses m1.size [(0x120, 32)]) -
        calculateMemoryGasCost m1.size) = 3 := by
    rw [paid1]
    decide
  let m2 := m1.write 0x120 (0 : U256).toBytes
  have paid2 : m2.size = 864 :=
    size_write_of_inside paid1 (by decide) _ _ (by decide)
  refine h801.mstore hc (pc := 0x23dd) (nextAt_trie (by decide +kernel)) (k := 3) cost_23dd (by omega) (c + 804) (by omega) fun _ h804 => ?_
  refine h804.bin hc (pc := 0x23de) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x100 (by decide +kernel) (c + 807) (by omega) fun _ h807 => ?_
  refine h807.dup hc (pc := 0x23df) 6 (v := 0x40) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 810) (by omega) fun _ h810 => ?_
  refine h810.dup hc (pc := 0x23e0) 6 (v := 0x100) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 813) (by omega) fun _ h813 => ?_
  refine h813.bin hc (pc := 0x23e1) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x140 (by decide +kernel) (c + 816) (by omega) fun _ h816 => ?_
  refine h816.mcopyEmpty (pc := 0x23e2) (c' := c + 819)
    (dec_plain hc (nextAt_trie (by decide +kernel))) copyEnabled (by omega) (by omega) fun _ h819 => ?_
  refine h819.push0 hc (pc := 0x23e3) (by decide) (nextAt_trie (by decide +kernel)) pushEnabled (by omega)
    (by simp only [List.length_cons]; omega) (c + 821) (by omega) fun _ h821 => ?_
  refine h821.dup hc (pc := 0x23e4) 5 (v := 0x40) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 824) (by omega) fun _ h824 => ?_
  refine h824.dup hc (pc := 0x23e5) 2 (v := 0x0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 827) (by omega) fun _ h827 => ?_
  refine h827.dup hc (pc := 0x23e6) 6 (v := 0x100) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 830) (by omega) fun _ h830 => ?_
  refine h830.bin hc (pc := 0x23e7) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x100 (by decide +kernel) (c + 833) (by omega) fun _ h833 => ?_
  refine h833.bin hc (pc := 0x23e8) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x140 (by decide +kernel) (c + 836) (by omega) fun _ h836 => ?_
  have cost_23e9 : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses m2.size [(0x140, 32)]) -
        calculateMemoryGasCost m2.size) = 3 := by
    rw [paid2]
    decide
  let m3 := m2.write 0x140 (0 : U256).toBytes
  have paid3 : m3.size = 864 :=
    size_write_of_inside paid2 (by decide) _ _ (by decide)
  refine h836.mstore hc (pc := 0x23e9) (nextAt_trie (by decide +kernel)) (k := 3) cost_23e9 (by omega) (c + 839) (by omega) fun _ h839 => ?_
  refine h839.bin hc (pc := 0x23ea) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x1f (by decide +kernel) (c + 842) (by omega) fun _ h842 => ?_
  refine h842.bin hc (pc := 0x23eb) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 845) (by omega) fun _ h845 => ?_
  refine h845.dup hc (pc := 0x23ec) 1 (v := 0x100) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 848) (by omega) fun _ h848 => ?_
  refine h848.bin hc (pc := 0x23ed) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x100 (by decide +kernel) (c + 851) (by omega) fun _ h851 => ?_
  refine h851.bin hc (pc := 0x23ee) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 854) (by omega) fun _ h854 => ?_
  refine h854.bin hc (pc := 0x23ef) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x40 (by decide +kernel) (c + 857) (by omega) fun _ h857 => ?_
  refine h857.swap hc (pc := 0x23f0) 0 (S' := 0x100 :: 0x40 :: 0x48c89491 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 860) (by omega) fun _ h860 => ?_
  have offset : m3.wordAt 0x100 = 0x20 := by
    rw [Memory.wordAt_write_disjoint m2 0x100 0x140 _ (Or.inr (by decide)),
      Memory.wordAt_write_disjoint m1 0x100 0x120 _ (Or.inr (by decide))]
    exact wordAt_mstore _ _ _
  have length : m3.wordAt 0x120 = 0 := by
    rw [Memory.wordAt_write_disjoint m2 0x120 0x140 _ (Or.inr (by decide))]
    exact wordAt_mstore _ _ _
  exact k _ h860 paid3 offset length

/-- A successful callback returning ABI-encoded empty bytes resumes the
actual unlock at pc `0x234c`. At zero outstanding delta count, the
deployed frame clears its lock and returns the empty bytes encoding. -/
theorem unlock_returnFromCallbackKeeps {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (notStatic : ctx.isStatic = false)
    (h : Sh W s [1, 0xa0, 0x48c89491] m G c)
    (reply : s.machine.returnData = emptyReply)
    (paid : m.size = 864)
    (countZero : (W.transientStorage.getD ctx.recipient .empty).get countSlotU256 = 0)
    (gas : c + 860 ≤ G) :
    ∃ out, RunKeeps ⟨0x234c, ctx, s⟩ (.ok (.finished emptyReply out)) (Blanc.Chain.CallView.CallsAre · []) ∧
      out.world = tstoreWorld W ctx.recipient unlockKey 0 ∧
      out.machine.gasLeft = G - (c + 860) := by
  have path : Reach ⟨0x234c, ctx, s⟩ fun r => r.pc = 0x23f1 ∧ r.context = ctx ∧
      ∃ encoded, encoded.size = 864 ∧ encoded.wordAt 0x100 = 0x20 ∧ encoded.wordAt 0x120 = 0 ∧
        Sh (tstoreWorld W ctx.recipient unlockKey 0) r.state [0x100, 0x40, 0x48c89491]
          encoded G (c + 860) := by
    refine (unlock_successfulReplyHeader hc fork h reply (by decide +kernel) (by omega) (by decide)).trans ?_
    rintro ⟨pc, actual, state⟩ ⟨atCopy, sameContext, h56, returnData⟩
    change pc = 0x2421 at atCopy
    change actual = ctx at sameContext
    subst pc
    subst actual
    have copyCost : Gas.veryLow + Gas.returnDataCopy * ceilDiv (64 : Nat) 32 +
        (calculateMemoryGasCost (memorySizeAfterAccesses m.size [(0xa0, 64)]) -
          calculateMemoryGasCost m.size) = 9 := by
      rw [paid]
      decide
    refine h56.returndatacopy (charge := 9) (c' := c + 65)
      (dec_plain hc (pc := 0x2421) (nextAt_trie (by decide +kernel)))
      returnData (by decide +kernel) copyCost (by omega) (by omega) fun _ h65 => ?_
    let m0 := m.write 0xa0 emptyReply
    change Sh W _ [0x40, 0xa0, 0x48c89491] m0 G (c + 65) at h65
    have paid0 : m0.size = 864 := size_write_of_inside paid (by decide) _ _ (by decide +kernel)
    obtain ⟨offset0, length0⟩ := emptyReply_words m 0xa0
    refine unlock_replyAllocate hc h65 paid0 (by omega) (by decide) fun _ h158 => ?_
    let m1 := m0.write 0x40 (0xe0 : U256).toBytes
    have paid1 : m1.size = 864 := size_write_of_inside paid0 (by decide) _ _ (by decide)
    have offset1 : m1.wordAt 0xa0 = 0x20 :=
      (Memory.wordAt_write_disjoint m0 0xa0 0x40 _ (Or.inl (by decide))).trans offset0
    have length1 : m1.wordAt 0xc0 = 0 :=
      (Memory.wordAt_write_disjoint m0 0xc0 0x40 _ (Or.inl (by decide))).trans length0
    refine unlock_replyDecode hc h158 paid1 (wordAt_mstore _ _ _) offset1 length1
      (by omega) (by decide) fun _ h412 => ?_
    let m2 := m1.write 0x40 (0x100 : U256).toBytes
    have paid2 : m2.size = 864 := size_write_of_inside paid1 (by decide) _ _ (by decide)
    refine unlock_replyCount hc fork h412 paid2 countZero (by omega) (by decide) fun _ h630 => ?_
    let m3 := m2.write 0xe0 (0 : U256).toBytes
    have paid3 : m3.size = 864 := size_write_of_inside paid2 (by decide) _ _ (by decide)
    let m4 := m3.write 0x100 (0 : U256).toBytes
    have paid4 : m4.size = 864 := size_write_of_inside paid3 (by decide) _ _ (by decide)
    have free : m4.wordAt 0x40 = 0x100 :=
      (Memory.wordAt_write_disjoint m3 0x40 0x100 _ (Or.inr (by decide))).trans
        ((Memory.wordAt_write_disjoint m2 0x40 0xe0 _ (Or.inr (by decide))).trans
          (wordAt_mstore _ _ _))
    have empty : m4.wordAt 0xe0 = 0 :=
      (Memory.wordAt_write_disjoint m3 0xe0 0x100 _ (Or.inr (by decide))).trans
        (wordAt_mstore _ _ _)
    exact unlock_replyEncode hc fork notStatic h630 paid4 free empty gas (by decide)
      (fun _ ready paid offset length => Reach.here ⟨rfl, rfl, _, paid, offset, length, ready⟩)
  obtain ⟨⟨pc, actual, state⟩, ⟨run⟩, atReturn, sameContext, encoded, size, offset, length, ready⟩ := path
  change pc = 0x23f1 at atReturn
  change actual = ctx at sameContext
  subst pc
  subst actual
  have decoded : HaltOp.At ctx.code 0x23f1 .return_ := by
    rw [HaltOp.At, hc, ← getOpT_eq codeTrie]
    rfl
  have inside : memorySizeAfterAccess encoded.size 0x100 64 = encoded.size := by
    rw [size]
    decide
  have bytes : (encoded.read 0x100 64).1 = emptyReply := by
    rw [show (64 : Nat) = 32 + 32 by decide, Memory.read_append,
      Memory.read_wordAt_bytes, Memory.read_wordAt_bytes, offset, length]
  obtain ⟨out, ⟨tail⟩, world, left⟩ := ready.returnBytes decoded inside bytes
  exact ⟨out, RunKeeps.prefix run (RunKeeps.ofHaltOp decoded ⟨tail⟩), world, left⟩

/-- `unlock_returnFromCallbackKeeps` without the calls. -/
theorem unlock_returnFromCallback {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (notStatic : ctx.isStatic = false)
    (h : Sh W s [1, 0xa0, 0x48c89491] m G c)
    (reply : s.machine.returnData = emptyReply)
    (paid : m.size = 864)
    (countZero : (W.transientStorage.getD ctx.recipient .empty).get countSlotU256 = 0)
    (gas : c + 860 ≤ G) :
    ∃ out, Nonempty (Frame.Run ⟨0x234c, ctx, s⟩ (.exit (.ok (.finished emptyReply out)))) ∧
      out.world = tstoreWorld W ctx.recipient unlockKey 0 ∧
      out.machine.gasLeft = G - (c + 860) := by
  obtain ⟨out, keeps, rest⟩ :=
    unlock_returnFromCallbackKeeps hc fork notStatic h reply paid countZero gas
  exact ⟨out, keeps.nonempty, rest⟩

/-- Connect the unlock return to the actually spawned callback and its settled
execution. The zero-count premise is on the world committed by that child. -/
theorem unlock_finishCallbackSpawnKeeps {r : Frame.Running} {child : Frame}
    {running : Frame.Running} {raw : Frame.Exit} {W : World}
    {returnedGas : Nat} {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (hc : r.context.code = code) (fork : WalkRules r.context.block.fork)
    (notStatic : r.context.isStatic = false)
    (spawn : step r = .ok (.spawn child ⟨.call 0xa0 0, false⟩ 0x234c))
    (entered : enter child = .run running) (run : Frame.Run running (.exit (.ok raw)))
    (settled : settle child raw = .ok (.success emptyReply returnedGas meter W sub trail))
    (stack : child.checkpoint.stack = [0xa0, 0x48c89491])
    (paid : child.checkpoint.memory.size = 864)
    (countZero : (W.transientStorage.getD r.context.recipient .empty).get countSlotU256 = 0)
    (gas : 860 ≤ child.checkpoint.gasLeft + returnedGas) :
    ∃ out, RunKeeps r (.ok (.finished emptyReply out)) (Blanc.Chain.CallView.CallsAre · [fun made inside =>
        made = ⟨some r.context, child.message, true, running.state.world, .ok raw >>= settle child⟩ ∧
        inside = Blanc.Chain.CallView.tried run]) ∧
      out.world = tstoreWorld W r.context.recipient unlockKey 0 ∧
      out.machine.gasLeft = child.checkpoint.gasLeft + returnedGas - 860 := by
  obtain ⟨resumed, restart, ready, reply⟩ := resumeCallSuccessNoCopy
    (ctx := r.context) (child := child) (offset := 0xa0) (returnedGas := returnedGas)
    (output := emptyReply) (W := W) (meter := meter) (sub := sub) (trail := trail)
    fork stack (by decide)
  obtain ⟨out, tail, world, left⟩ :=
    unlock_returnFromCallbackKeeps hc fork notStatic ready reply paid countZero (by simpa only [Nat.zero_add] using gas)
  have restartRaw : resumeCaller r.context.block.rules child ⟨.call 0xa0 0, false⟩
      (.ok raw >>= settle child) = .ok resumed := by
    change resumeCaller r.context.block.rules child _ (settle child raw) = .ok resumed
    rw [settled]
    exact restart
  exact ⟨out, RunKeeps.ranAre (Qc := fun _ => True) spawn entered ⟨run, trivial⟩ restartRaw
    (fun c _ => ⟨rfl, congrArg Blanc.Chain.CallView.tried (Subsingleton.elim c run)⟩) tail, world, by
    simpa only [Nat.zero_add] using left⟩

/-- `unlock_finishCallbackSpawnKeeps` without the calls. -/
theorem unlock_finishCallbackSpawn {r : Frame.Running} {child : Frame}
    {running : Frame.Running} {raw : Frame.Exit} {W : World}
    {returnedGas : Nat} {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (hc : r.context.code = code) (fork : WalkRules r.context.block.fork)
    (notStatic : r.context.isStatic = false)
    (spawn : step r = .ok (.spawn child ⟨.call 0xa0 0, false⟩ 0x234c))
    (entered : enter child = .run running) (run : Frame.Run running (.exit (.ok raw)))
    (settled : settle child raw = .ok (.success emptyReply returnedGas meter W sub trail))
    (stack : child.checkpoint.stack = [0xa0, 0x48c89491])
    (paid : child.checkpoint.memory.size = 864)
    (countZero : (W.transientStorage.getD r.context.recipient .empty).get countSlotU256 = 0)
    (gas : 860 ≤ child.checkpoint.gasLeft + returnedGas) :
    ∃ out, Nonempty (Frame.Run r (.exit (.ok (.finished emptyReply out)))) ∧
      out.world = tstoreWorld W r.context.recipient unlockKey 0 ∧
      out.machine.gasLeft = child.checkpoint.gasLeft + returnedGas - 860 := by
  obtain ⟨out, keeps, rest⟩ :=
    unlock_finishCallbackSpawnKeeps hc fork notStatic spawn entered run settled stack paid countZero gas
  exact ⟨out, keeps.nonempty, rest⟩


/-- A fresh unlock call executes its deployed lock and opens the actual callback.
If that child settles with empty bytes and a zero delta count, the unlock
successfully settles with its own lock cleared. The caller reserve suffices
even when the callback refunds no gas. -/
theorem unlock_successfulCallKeepsAt {f : Frame} {a : Address}
    {Qc : World → List Blanc.Chain.CallView.Item → Prop}
    (R : Req f.message.context)
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (locked : FlagClear f.checkpoint.world f.message.context)
    (ordinary : getDelegatedCodeAddress
      (f.checkpoint.world.state.get f.message.context.caller).code = none)
    (depth : f.message.context.depthLeft ≠ 0)
    (gas : 58730 ≤ f.message.gas) (width : f.message.gas < 2 ^ 256)
    (callback : ∀ entered atCall acc, enter f = .run entered →
      Nonempty (Frame.Run.Prefix entered atCall) →
      let child := callbackChild f.message.context f.checkpoint.world atCall.state f.message.gas acc
      step atCall = .ok (.spawn child ⟨.call 0xa0 0, false⟩ 0x234c) →
      child.checkpoint.world = unlockedWorld f.checkpoint.world f.message.context →
      except64th (f.message.gas - 3690) ≤ child.message.gas →
      child.message.gas < 2 ^ 256 →
      ∃ running raw left meter world sub trail,
        enter child = .run running ∧ RunKeeps running (.ok raw) (Qc world) ∧
        settle child raw = .ok (.success emptyReply left meter world sub trail) ∧
        (world.transientStorage.getD f.message.context.recipient .empty).get countSlotU256 = 0) :
    ∃ running out meter world sub trail,
      enter f = .run running ∧
      RunKeeps running (.ok (.finished emptyReply out)) (Blanc.Chain.CallView.CallsAre · [fun made inside =>
        made.caller = some f.message.context ∧ made.ranCode = true ∧
        Blanc.Chain.CallView.succeeded made.result = true ∧
        (∃ cr raw, ∃ run : Frame.Run cr (.exit raw),
          cr.context = made.message.context ∧ inside = Blanc.Chain.CallView.tried run) ∧
        Qc world (Blanc.Chain.CallView.calls inside)]) ∧
      out.world = tstoreWorld world f.message.context.recipient unlockKey 0 ∧
      settle f (.finished emptyReply out) = .ok (.success emptyReply out.machine.gasLeft meter
        (tstoreWorld world f.message.context.recipient unlockKey 0) sub trail) := by
  obtain ⟨⟨entryPc, entryContext, initial⟩, entered, atEntry, sameEntryContext, fresh⟩ :=
    enter_call_fresh kind R.noValue callee notPrecompile
  change entryPc = 0 at atEntry
  change entryContext = f.message.context at sameEntryContext
  subst entryPc
  subst entryContext
  obtain ⟨⟨callPc, callContext, state⟩, ⟨preCall⟩, atCall, sameCallContext, ready, acc, bounded, spawn⟩ :=
    to_callback_call R locked ordinary depth fresh (by omega) width
  change callPc = 0x234b at atCall
  change callContext = f.message.context at sameCallContext
  subst callPc
  subst callContext
  let child := callbackChild f.message.context f.checkpoint.world state f.message.gas acc
  have actual : step ⟨0x234b, f.message.context, state⟩ =
      .ok (.spawn child ⟨.call 0xa0 0, false⟩ 0x234c) := spawn
  have childWorld : child.checkpoint.world = unlockedWorld f.checkpoint.world f.message.context :=
    ready.world
  have childFloor : except64th (f.message.gas - 3690) ≤ child.message.gas :=
    callbackChild_gas_ge bounded
  have childWidth : child.message.gas < 2 ^ 256 :=
    Nat.lt_of_le_of_lt callbackChild_gas_le width
  obtain ⟨running, raw, left, meter, world, sub, trail, childEntered, ⟨run, hrun⟩, settled, countZero⟩ :=
    callback _ _ acc entered ⟨preCall.1⟩ actual childWorld childFloor childWidth
  have paid : child.checkpoint.memory.size = 864 := by
    change memorySizeAfterAccesses state.machine.memory.size [(0xa0, 0x284), (0xa0, 0)] = 864
    rw [ready.memory, mem5_size]
    decide
  have reserve : child.checkpoint.gasLeft = (f.message.gas - 1090 - acc) / 64 := by
    change state.machine.gasLeft - (except64th (f.message.gas - 1090 - acc) + acc) = _
    rw [ready.gas]
    unfold except64th
    omega
  have enough : 860 ≤ child.checkpoint.gasLeft + left := by
    rw [reserve]
    omega
  obtain ⟨out, tail, returnedWorld, _⟩ :=
    unlock_finishCallbackSpawnKeeps R.code R.fork R.notStatic actual childEntered run settled
      rfl paid countZero enough
  let touched := out.recordTouch f.message.context.block.rules true f.message.context.recipient
  refine ⟨_, out, touched.machine.stateGas, world, touched.substate, touched.trail, entered,
    RunKeeps.prefix preCall (tail.mono fun L hL =>
      Blanc.Chain.CallView.CallsAre.mono (.cons (fun made inside ⟨hm, hi⟩ => by
        subst hm hi
        exact ⟨rfl, rfl, by
          change Blanc.Chain.CallView.succeeded (settle child raw) = true
          rw [settled]
          rfl, ⟨running, .ok raw, run, Frame.enter_run_context childEntered, rfl⟩, hrun⟩)
        .nil) hL), returnedWorld, ?_⟩
  rw [MessageExecution.settle_ok_call f emptyReply out kind]
  change Except.ok (Frame.Result.success emptyReply out.machine.gasLeft touched.machine.stateGas
      out.world touched.substate touched.trail) = _
  rw [returnedWorld]

/-- `unlock_successfulCallKeepsAt` with the callback's calls read without its returned world. -/
theorem unlock_successfulCallKeeps {f : Frame} {a : Address}
    {Qc : List Blanc.Chain.CallView.Item → Prop}
    (R : Req f.message.context)
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (locked : FlagClear f.checkpoint.world f.message.context)
    (ordinary : getDelegatedCodeAddress
      (f.checkpoint.world.state.get f.message.context.caller).code = none)
    (depth : f.message.context.depthLeft ≠ 0)
    (gas : 58730 ≤ f.message.gas) (width : f.message.gas < 2 ^ 256)
    (callback : ∀ entered atCall acc, enter f = .run entered →
      Nonempty (Frame.Run.Prefix entered atCall) →
      let child := callbackChild f.message.context f.checkpoint.world atCall.state f.message.gas acc
      step atCall = .ok (.spawn child ⟨.call 0xa0 0, false⟩ 0x234c) →
      child.checkpoint.world = unlockedWorld f.checkpoint.world f.message.context →
      except64th (f.message.gas - 3690) ≤ child.message.gas →
      child.message.gas < 2 ^ 256 →
      ∃ running raw left meter world sub trail,
        enter child = .run running ∧ RunKeeps running (.ok raw) Qc ∧
        settle child raw = .ok (.success emptyReply left meter world sub trail) ∧
        (world.transientStorage.getD f.message.context.recipient .empty).get countSlotU256 = 0) :
    ∃ running out meter world sub trail,
      enter f = .run running ∧
      RunKeeps running (.ok (.finished emptyReply out)) (Blanc.Chain.CallView.CallsAre · [fun made inside =>
        made.caller = some f.message.context ∧ made.ranCode = true ∧
        Blanc.Chain.CallView.succeeded made.result = true ∧
        (∃ cr raw, ∃ run : Frame.Run cr (.exit raw),
          cr.context = made.message.context ∧ inside = Blanc.Chain.CallView.tried run) ∧
        Qc (Blanc.Chain.CallView.calls inside)]) ∧
      out.world = tstoreWorld world f.message.context.recipient unlockKey 0 ∧
      settle f (.finished emptyReply out) = .ok (.success emptyReply out.machine.gasLeft meter
        (tstoreWorld world f.message.context.recipient unlockKey 0) sub trail) :=
  unlock_successfulCallKeepsAt (Qc := fun _ => Qc) R kind callee notPrecompile locked ordinary depth gas
    width callback

/-- `unlock_successfulCallKeeps` without the calls. -/
theorem unlock_successfulCall {f : Frame} {a : Address}
    (R : Req f.message.context)
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (locked : FlagClear f.checkpoint.world f.message.context)
    (ordinary : getDelegatedCodeAddress
      (f.checkpoint.world.state.get f.message.context.caller).code = none)
    (depth : f.message.context.depthLeft ≠ 0)
    (gas : 58730 ≤ f.message.gas) (width : f.message.gas < 2 ^ 256)
    (callback : ∀ entered atCall acc, enter f = .run entered →
      Nonempty (Frame.Run.Prefix entered atCall) →
      let child := callbackChild f.message.context f.checkpoint.world atCall.state f.message.gas acc
      step atCall = .ok (.spawn child ⟨.call 0xa0 0, false⟩ 0x234c) →
      child.checkpoint.world = unlockedWorld f.checkpoint.world f.message.context →
      except64th (f.message.gas - 3690) ≤ child.message.gas →
      child.message.gas < 2 ^ 256 →
      ∃ running raw left meter world sub trail,
        enter child = .run running ∧ Nonempty (Frame.Run running (.exit (.ok raw))) ∧
        settle child raw = .ok (.success emptyReply left meter world sub trail) ∧
        (world.transientStorage.getD f.message.context.recipient .empty).get countSlotU256 = 0) :
    ∃ running out meter world sub trail,
      enter f = .run running ∧ Nonempty (Frame.Run running (.exit (.ok (.finished emptyReply out)))) ∧
      out.world = tstoreWorld world f.message.context.recipient unlockKey 0 ∧
      settle f (.finished emptyReply out) = .ok (.success emptyReply out.machine.gasLeft meter
        (tstoreWorld world f.message.context.recipient unlockKey 0) sub trail) := by
  obtain ⟨running, out, meter, world, sub, trail, entered, keeps, rest⟩ :=
    unlock_successfulCallKeeps (Qc := fun _ => True) R kind callee notPrecompile locked ordinary
      depth gas width (fun entered atCall acc enter pre spawn world floor wide => by
        obtain ⟨running, raw, left, meter, world, sub, trail, childEntered, ⟨run⟩, rest⟩ :=
          callback entered atCall acc enter pre spawn world floor wide
        exact ⟨running, raw, left, meter, world, sub, trail, childEntered, ⟨run, trivial⟩, rest⟩)
  exact ⟨running, out, meter, world, sub, trail, entered, keeps.nonempty, rest⟩

end Blanc.Lift.UniswapV4.PoolManager.GasUnlock

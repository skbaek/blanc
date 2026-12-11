import Blanc.Chain.TriedCallFrames
import Blanc.Uniswap.V4.Proof.IntegritySpanCarry
import Blanc.Uniswap.V4.Headline.WithdrawalCall

/-!
# The frame of a call tried in the next transaction

Goal `blanc-uniswap-line-v1`, the per-call layer, part 1. A call `c` tried in a block's next
transaction (`TriedInNext`: `c ∈ callsTried [] [allTried execution]`) is, when its code ran, one of
the frames of the transaction's run (`Frame.Run.frames execution.run`): a frame `G` that starts in
the call's start world with the call's message context, whose own run lists what `c` lists inside
it (`tried G.run = c.made.inside`), and that has the facts a walk of the two contracts' code needs
where it starts (`TriedFrame`): the manager's entry facts (`FrameEntryFacts`) and the position
manager's code at its address. It is the
transaction's own frame for the transaction's own call, and otherwise the frame entered from a
child a node of another such frame spawned (`CallFrame`). A call whose code did not run lists
nothing inside it. This is `callTried_frame`.

The request carry (`requestCarryX`, `ReqFrm`) reads a frame through `tried F.run`, its start world
and its context, which is what `callTried_frame` relates to the call.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **A call tried in a list of items is listed in it**, nested calls included (`everywhere`), with
what it tried and the world after it. -/
theorem mem_everywhere_of_callsTried :
    ∀ (done items : List Item) {c : CallTried}, c ∈ callsTried done items →
      Item.call c.made.call c.made.inside c.made.after ∈ everywhere items
  | _, [], _, member => by
    rw [callsTried] at member
    cases member
  | done, .step before :: rest, _, member => by
    rw [callsTried] at member
    rw [everywhere]
    exact List.mem_cons_of_mem _ (mem_everywhere_of_callsTried _ rest member)
  | done, .call made inside after :: rest, _, member => by
    rw [callsTried] at member
    rw [everywhere]
    rcases List.mem_cons.mp member with rfl | member
    · exact List.mem_cons_self
    rcases List.mem_append.mp member with member | member
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_everywhere_of_callsTried _ inside member))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_everywhere_of_callsTried _ rest member))
termination_by _ items => sizeOf items

/-- **A frame with what a walk of the two contracts' code needs where it starts**: the manager's
entry facts (among them, the manager's code run when the frame runs as the manager) and the
position manager's code at its address.

That the position manager's code runs when the frame runs as the position manager is not here: the
position manager's own `DELEGATECALL` (in `multicall`) enters a frame running as it with the code
the call names, so it is a fact of the call (`PosmCodeRunsIn`), not of every frame. The code a
frame runs is its context's (`G.start.context.code`), which `callTried_frame` equates with the
call's message context. -/
structure TriedFrame (G : Frame.Run.Node) : Prop where
  facts : FrameEntryFacts G
  posmStored : G.start.state.world.state.getCode Posm.addr = Posm.code

/-- **Every child a frame enters inherits `TriedFrame`.** -/
theorem TriedFrame.child {F w : Frame.Run.Node} {f : Frame} {p : Pending} {pc : Nat} {cr : Frame.Running}
    {out : Except Fault Frame.Exit} (run : Frame.Run cr (.exit out)) (h : TriedFrame F)
    (inSpine : w ∈ Frame.Run.spine F.run) (stepped : step w.start = .ok (.spawn f p pc))
    (entered : enter f = .run cr) : TriedFrame ⟨cr, out, run⟩ := by
  have stored : w.start.state.world.state.getCode Posm.addr = Posm.code :=
    (spine_keep_code F.run Posm.code_size_ne h.posmStored).1 w inSpine
  have coded : (w.start.state.world.state.get Posm.addr).code.size ≠ 0 := by
    change (w.start.state.world.state.getCode Posm.addr).size ≠ 0
    rw [stored]
    exact Posm.code_size_ne
  refine ⟨h.facts.childAt inSpine run stepped entered, ?_⟩
  change (cr.state.world.state.get Posm.addr).code = Posm.code
  rw [(enter_code stepped coded).1 cr entered]
  exact stored

/-- **The frame of a call tried in the next transaction.** For a call `c` tried in the block's next
transaction, from a state where both contracts hold their code: if `c`'s code did not run, it lists
nothing inside it; if it ran, it ran a frame `G` of the transaction's run with `TriedFrame`, which
starts in `c`'s start world with `c`'s message context and whose run lists what `c` lists inside
it. `G` is the transaction's own frame for the transaction's own call (`ownCall`), and otherwise
the frame entered from a child a node of a frame with `TriedFrame` spawned (`CallFrame`). -/
theorem callTried_frame {hist : History} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {c : CallTried}
    (codes : CodesAt landing.state) (triedIn : TriedInNext landing tx admitted execution c) :
    (c.made.call.ranCode = false → c.made.inside = []) ∧
      (c.made.call.ranCode = true → ∃ G ∈ Frame.Run.frames execution.run, TriedFrame G ∧
        c.made.call.start = G.start.state.world ∧ G.start.context = c.made.call.message.context ∧
        c.made.inside = tried G.run ∧
        (c = ownCall execution ∨ CallFrame TriedFrame c.made.call c.made.inside G)) := by
  obtain ⟨admits, isRun, member⟩ := triedIn
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  obtain ⟨prep, f, ⟨hp, refund, framed⟩, entry⟩ := isRun
  have root : TriedFrame (rootNode execution) := by
    have facts : FrameEntryFacts (rootNode execution) :=
      (execution_rootEntry admits ⟨prep, f, ⟨hp, refund, framed⟩, entry⟩).facts
        (transactionStart_rootCode noGas codes.2 hp framed entry).1
    have posm : RootCodeAt execution Posm.addr Posm.code :=
      transactionStart_rootCodeAt noGas Posm.code_size_ne Posm.code_not_designator codes.1 hp framed entry
    exact ⟨facts, posm.entry⟩
  have rootMem : rootNode execution ∈ Frame.Run.frames execution.run := by
    rw [frames_eq_ranNodes]
    exact List.mem_cons_self
  unfold allTried at member
  rw [callsTried] at member
  rcases List.mem_cons.mp member with rfl | member
  · refine ⟨fun ran => (nomatch ran), fun _ => ⟨rootNode execution, rootMem, root, rfl, ?_, rfl, .inl rfl⟩⟩
    exact (Frame.enterWith_run execution.entered).2.1
  rcases List.mem_append.mp member with member | member
  · have listed : Item.call c.made.call c.made.inside c.made.after ∈ everywhere (tried (rootNode execution).run) :=
      mem_everywhere_of_callsTried _ _ member
    obtain ⟨none, some⟩ := tried_call_frame (P := TriedFrame)
      (fun run h inSpine stepped entered => h.child run inSpine stepped entered) (rootNode execution) root listed
    refine ⟨none, fun ran => ?_⟩
    obtain ⟨G, inFrames, frame⟩ := some ran
    exact ⟨G, inFrames, frame.holds, frame.start, frame.context, frame.inside, .inr frame⟩
  · rw [callsTried] at member
    cases member

end Blanc.V4.Proof

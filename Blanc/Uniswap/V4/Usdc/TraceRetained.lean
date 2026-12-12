import Blanc.Uniswap.V4.Usdc.TraceBefore
import Blanc.Uniswap.V4.Proof.WithdrawalRequestEnvelope

/-! # What survives a successful call

A successful child can still leave no effects if its caller fails to resume.
The attempted trace then records the entry world. When the caller does resume,
the recorded child trace obeys the rules, including for unrelated contracts.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline Blanc.V4.Proof

variable {hist : History} {landing : BlockInProgress hist} {root : TopLevel.Execution}
    {freshAt readAt : Nat} {r : Address} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {c : CallTried}

private theorem done_rules {site : Frame.Run.Node} {f : Frame}
    {state : Frame.State} {pc : Nat} (h : OpenSite (rootNode root) site)
    (other : site.start.context.recipient ≠ usdc)
    {res : Except Fault Frame.Result} (head : site.head = .callDone f res pc state) :
    RulesOver usdcBook f.enteredWorld
      [.call ⟨some site.start.context, f.message, false, f.enteredWorld, res⟩ [] state.world]
      state.world := by
  obtain ⟨W, _, route, mem⟩ := h
  rcases site with ⟨b, out, run⟩
  cases run with
  | @callDone _ child pending k result s _ stepped entered returned rest =>
    simp only [Frame.Run.Node.head, Frame.Run.Head.callDone.injEq] at head
    obtain ⟨rfl, rfl, rfl, rfl⟩ := head
    obtain ⟨i, spine⟩ := List.mem_iff_getElem?.mp mem
    let d : DoneAt W i := ⟨b, child, pending, k, result, s, out, stepped, entered, returned, rest, spine⟩
    exact route.doneRules d other
  | halt | next | callRan | callDoneEnd | callRanEnd => cases head

theorem Live.retained (live : Live landing root freshAt readAt r)
    (entry : FrameEntryFacts (rootNode root))
    (triedIn : TriedOutside usdc landing tx admitted root c)
    (ok : succeeded c.made.call.result = true) :
    RulesOver usdcBook c.made.call.start [c.made.kept] c.made.after ∨
      c.made.after = c.made.call.start := by
  have recent := triedNextRoot_managerFork triedIn.1
  rcases triedInNext_reached (P := fun _ => True) (fun _ _ _ _ _ => trivial)
      trivial triedIn.1 triedIn.2 with rfl | ⟨G, child⟩ | ⟨site, done⟩
  · left
    rw [withdrawal_ownCall_kept_eq_executionDid root ok]
    exact live.current.rules entry live.silent live.reading.apart recent
  · rcases child.outcome with ⟨prior, node, call, _, walk, other, eq, made, childEq, after⟩ | same
    · left
      obtain ⟨⟨_, stored, W, parent, route, mem⟩, _⟩ :=
        live.prefix entry recent walk (known := prior) (fun _ mem => mem)
      rw [← eq] at mem other stored
      obtain ⟨i, spine⟩ := List.mem_iff_getElem?.mp mem
      let d : RanAt W i := { call with onSpine := spine }
      have back := live.returned recent route parent d other stored.ready
      have rules := back.rules entry live.silent live.reading.apart recent
      rw [made] at ok
      rw [CallMade.kept, made, child.inside, childEq, after]
      have same := keeping_if_succeeded call.f call.child
      change succeeded (call.raw >>= settle call.f) = true at ok
      rw [ite_eq_left ok, ite_eq_left ok] at same
      change RulesOver usdcBook call.made.start
        [.call call.made (keeping (fun _ => False) (tried call.child)) call.state.world] call.state.world
      rw [same]
      unfold RanAt.item at rules
      rw [ite_eq_left (show succeeded d.made.result = true from ok)] at rules
      exact rules
    · exact .inr same
  · obtain ⟨_, _, walk⟩ := done.reached
    obtain ⟨f, _, _, _, _, message, start, resumed | ended⟩ := done.spawn
    · left
      obtain ⟨state, head, _, after⟩ := resumed
      have callEq : c.made.call =
          ⟨some site.start.context, f.message, false, f.enteredWorld, c.made.call.result⟩ := by
        rw [← done.caller, ← message, ← done.ranCode, ← start]
      rw [CallMade.kept, done.inside, keeping, after, callEq]
      exact done_rules ((OpenSite.root live.current).reached walk) done.other head
    · exact .inr (ended.2.2.trans start.symm)

end Blanc.V4.Usdc.Trace

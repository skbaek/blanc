import Blanc.Composition.Uniswap.V4.Usdc.TraceBefore
import Blanc.Lift.CallKeepWorld
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalRequestEnvelope

/-! # What survives a successful call

A caller has room for a successful reply on the supported forks. The recorded
trace of a successful call obeys the rules, including for unrelated contracts.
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
      state.world ∧
    Keeps r (.call ⟨some site.start.context, f.message, false, f.enteredWorld, res⟩ [] state.world) := by
  obtain ⟨W, _, route, mem⟩ := h
  rcases site with ⟨b, out, run⟩
  cases run with
  | @callDone _ child pending k result s _ stepped entered returned rest =>
    simp only [Frame.Run.Node.head, Frame.Run.Head.callDone.injEq] at head
    obtain ⟨rfl, rfl, rfl, rfl⟩ := head
    obtain ⟨i, spine⟩ := List.mem_iff_getElem?.mp mem
    let d : DoneAt W i := ⟨b, child, pending, k, result, s, out, stepped, entered, returned, rest, spine⟩
    exact ⟨route.doneRules d other, route.done d⟩
  | halt | next | callRan | callDoneEnd | callRanEnd => cases head

theorem OpenSite.noLostSuccess {site : Frame.Run.Node} {f : Frame}
    {p : Pending} {pc : Nat} {res : Except Fault Frame.Result}
    (h : OpenSite (rootNode root) site) (spawn : step site.start = .ok (.spawn f p pc))
    (lost : resumeCaller site.start.context.block.rules f p res = .error site.exit)
    (ok : succeeded res = true) : False := by
  obtain ⟨W, _, route, mem⟩ := h
  obtain ⟨path, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine W site).mpr mem
  have small : W.start.state.stack.length ≤ 1024 := by
    change W.start.state.machine.stack.length ≤ 1024
    rw [route.fresh.stack]
    decide
  have room := (reaches_of_prefix path).room small spawn
  have legacy : site.start.context.block.rules.stateGas.isSome = false := by
    rw [spine_context W.run site mem, route.legacy]
    rfl
  cases res with
  | error => cases ok
  | ok result =>
    have settled := resume_of_room site.start.context.block.rules p f.checkpoint result room
      (fun active => by rw [legacy] at active; cases active)
      (fun active => by rw [legacy] at active; cases active)
    rw [resumeCaller, settled] at lost
    cases lost

theorem Live.retained (live : Live landing root freshAt readAt r)
    (triedIn : TriedOutside usdc landing tx admitted root c)
    (ok : succeeded c.made.call.result = true) :
    (FrameEntryFacts (rootNode root) →
      RulesOver usdcBook c.made.call.start [c.made.kept] c.made.after) ∧
    (UsdcRolesSendNothing r [c.made.kept] → KeepsUsdcUsable r [c.made.kept]) := by
  have recent := triedNextRoot_managerFork triedIn.1
  rcases triedInNext_reached (P := fun _ => True) (fun _ _ _ _ _ => trivial)
      trivial triedIn.1 triedIn.2 with rfl | ⟨G, child⟩ | ⟨site, done⟩
  · rw [withdrawal_ownCall_kept_eq_executionDid root ok]
    exact ⟨fun entry => live.current.rules entry live.silent live.reading.apart recent,
      fun roles => live.current.keeps live.silent live.reading.apart roles (fun _ m => m)⟩
  · rcases child.outcome with ⟨prior, node, call, _, walk, other, eq, made, childEq, after⟩ | same
    · have coded := live.current.routed.coded (spine_self_mem (rootNode root))
      obtain ⟨_, stored, W, parent, route, mem⟩ :=
        (live.prefixRules recent).rulesOver reads_proxy walk rfl coded live.stored
          (OpenSite.root live.current)
      rw [← eq] at mem other stored
      obtain ⟨i, spine⟩ := List.mem_iff_getElem?.mp mem
      let d : RanAt W i := { call with onSpine := spine }
      have back := live.returned recent route parent d other stored.ready
      rw [made] at ok
      have kept : c.made.kept = d.item := by
        rw [CallMade.kept, made, child.inside, childEq, after]
        have same := keeping_if_succeeded call.f call.child
        change succeeded (call.raw >>= settle call.f) = true at ok
        rw [ite_eq_left ok, ite_eq_left ok] at same
        change Item.call call.made (keeping (fun _ => False) (tried call.child)) call.state.world = d.item
        rw [same, RanAt.item, ite_eq_left (show succeeded d.made.result = true from ok)]
        rfl
      rw [kept, made, after]
      exact ⟨fun entry => back.rules entry live.silent live.reading.apart recent,
        fun roles _ _ _ mem => back.keeps live.silent live.reading.apart roles (fun _ m => m) _ mem⟩
    · obtain ⟨_, _, _, _, _, _, walk, spawn, lost, _⟩ := same
      exact ((OpenSite.root live.current).reached walk |>.noLostSuccess spawn lost ok).elim
  · obtain ⟨_, _, walk⟩ := done.reached
    obtain ⟨f, _, _, spawn, _, message, start, resumed | ended⟩ := done.spawn
    · obtain ⟨state, head, _, after⟩ := resumed
      have callEq : c.made.call =
          ⟨some site.start.context, f.message, false, f.enteredWorld, c.made.call.result⟩ := by
        rw [← done.caller, ← message, ← done.ranCode, ← start]
      rw [CallMade.kept, done.inside, keeping, after, callEq]
      have ends := done_rules (r := r) ((OpenSite.root live.current).reached walk) done.other head
      refine ⟨fun _ => ends.1, ?_⟩
      intro _ _ _ _ mem
      simp only [everywhere, List.nil_append, List.mem_singleton] at mem
      cases mem
      exact ends.2
    · exact ((OpenSite.root live.current).reached walk |>.noLostSuccess spawn ended.2.1 ok).elim

/-- Every outside call obeys the rules on what it retains. On failure its
inner trace is discarded, and even the manager's full word is restored. -/
theorem Live.effects (live : Live landing root freshAt readAt r)
    (entry : FrameEntryFacts (rootNode root))
    (tried : TriedOutside usdc landing tx admitted root c) :
    RulesOver usdcBook c.made.call.start
      [.call c.made.call (if succeeded c.made.call.result then
        keeping (fun _ => False) c.made.inside else []) c.made.after] c.made.after := by
  split
  · rename_i ok
    exact (live.retained tried ok).1 entry
  rename_i failed
  have restored := (live.current.failure_restores tried (Bool.eq_false_iff.mpr failed)).symm
  refine RulesOver.of_call reads_proxy ?_ ⟨?_, ?_⟩ ?_
  · rw [movesFrom_nil]
    exact ⟨(fun _ mem => nomatch mem), restored⟩
  · intro amount _
    refine ⟨amount, c.made.call.start, by rw [within], ?_⟩
    have same : ProxyWithin.managerBalance c.made.call.start =
        ProxyWithin.managerBalance c.made.after :=
      ProxyWithin.balance_of_slot (congrArg U256.toNat
        (congrFun restored (v1BalanceSlot manager).toU256))
    change (fallTo ProxyWithin.managerBalance _ _ _).isSome
    rw [ProxyWithin.fall_unchanged same]
    rfl
  · intro _ x answer
    cases result : c.made.call.result with
    | error => rw [result] at answer; cases answer
    | ok out =>
      rw [result] at failed answer
      cases out <;> first | cases answer | exact (failed rfl).elim
  · intro _ _ _ mem
    rw [everywhere] at mem
    exact nomatch mem

/-- A call preserves usability at its two ends and so does each call it retained.
On failure the inner effects disappear and the two ends agree on every word. -/
theorem Live.keepsEffects (live : Live landing root freshAt readAt r)
    (tried : TriedOutside usdc landing tx admitted root c) :
    let effects := [Item.call c.made.call (if succeeded c.made.call.result then
      keeping (fun _ => False) c.made.inside else []) c.made.after]
    UsdcRolesSendNothing r effects → KeepsUsdcUsable r effects := by
  dsimp only
  split
  · rename_i ok
    exact (live.retained tried ok).2
  rename_i failed
  intro _ _ _ _ mem
  simp only [everywhere, List.nil_append, List.mem_singleton] at mem
  cases mem
  intro _ prior
  exact readsUsable prior (live.current.failure_restores tried (Bool.eq_false_iff.mpr failed))

end Blanc.V4.Usdc.Trace

import Blanc.Composition.Uniswap.V4.Proof.RulesPrefixMoves
import Blanc.Composition.Uniswap.V4.Usdc.TraceLiveCalls

/-! # USDC accounting up to a call outside the token

The prior calls that returned are checked in the frames actually visited. A call
that finished during entry preserves the proxy's storage. A child that ran code
provides the recorded moves or a rollback to its entry storage.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline Blanc.V4.Proof

variable {hist : History} {landing : BlockInProgress hist} {root : TopLevel.Execution}
    {freshAt readAt : Nat} {r : Address} {F : Frame.Run.Node} {i : Nat}

theorem Routed.doneRules (frm : Routed F) (c : DoneAt F i) (other : c.r.context.recipient ≠ usdc) :
    RulesOver usdcBook c.f.enteredWorld [c.item] c.state.world := by
  let n : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
  have mem : n ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have safe := protected_of_code (frm.coded mem)
  have start := spawn_enteredWorld_kept c.stepped other safe
  have finish := c.kept.2 usdc safe
  refine RulesOver.of_call reads_proxy ?_
    ⟨ProxyWithin.doneAt c, BalanceQuery.doneAt c frm.legacy⟩ ?_
  · rw [movesFrom_nil]
    exact ⟨(fun _ mem => nomatch mem),
      (words_eq_of_storage start.storage).trans (words_eq_of_storage finish.storage).symm⟩
  · intro _ _ _ member
    rw [everywhere] at member
    exact nomatch member

theorem Live.prefixRules (live : Live landing root freshAt readAt r)
    (recent : root.running.context.block.fork ∈ managerForks) :
    PrefixMoveRules usdcBook (OpenSite (rootNode root))
      (Stored hist (observed landing root) freshAt r) (FrameEntryFacts (rootNode root)) := by
  refine ⟨fun h => h.next, fun h => h.enter, ?_, ?_⟩
  · rintro site c atSite ⟨F, _, frm, mem⟩ other _ _
    rw [← atSite] at mem other
    obtain ⟨i, spine⟩ := List.mem_iff_getElem?.mp mem
    let d : DoneAt F i := { c with onSpine := spine }
    exact frm.doneRules d other
  · rintro site c atSite ⟨F, parent, frm, mem⟩ other _ stored
    rw [← atSite] at mem other stored
    obtain ⟨i, spine⟩ := List.mem_iff_getElem?.mp mem
    let d : RanAt F i := { c with onSpine := spine }
    have child := live.returned recent frm parent d other stored.ready
    have start := (child_start_words ProxyCarry.code_size_ne d.stepped d.entered
      (frm.codes.spine d.node_mem).proxy).1
    exact ⟨fun entry => child.rules entry live.silent live.reading.apart recent,
      child.restore live.silent live.reading.apart (by rw [start]; exact stored)⟩

/-- On reaching a site, the prior items obey the token rules and the recorded
balances still cover the holders. Usability along these items is conditional
only on the conduct of the privileged roles in the known call trace. -/
theorem Live.prefix (live : Live landing root freshAt readAt r)
    (recent : root.running.context.block.fork ∈ managerForks)
    {site : Frame.Run.Node} {before known : List Item}
    (reached : ReachedOutside usdc (rootNode root) before site)
    (seen : ∀ x ∈ everywhere before, x ∈ everywhere known)
    (roles : UsdcRolesSendNothing r known)
    (available : Available r (wordsOf usdc root.running.state.world)) :
    ((FrameEntryFacts (rootNode root) → RulesOver usdcBook landing.world before site.start.state.world) ∧
      Stored hist (observed landing root) freshAt r (wordsOf usdc site.start.state.world) ∧
      OpenSite (rootNode root) site) ∧
    (∀ x ∈ everywhere before, Keeps r x) ∧
    Available r (wordsOf usdc site.start.state.world) := by
  have coded : ((rootNode root).start.state.world.state.get usdc).code.size ≠ 0 :=
    live.current.routed.coded (spine_self_mem _)
  refine (live.prefixRules recent).withItems (start := landing.world) reads_proxy reached
    live.same coded live.stored (OpenSite.root live.current) (Keeps r) known (Available r)
    available seen (fun _ => trivial) ?_ ?_
  · rintro node c atNode ⟨F, _, frm, mem⟩ _ _ _ _ x member
    rw [← atNode] at mem
    obtain ⟨i, spine⟩ := List.mem_iff_getElem?.mp mem
    let d : DoneAt F i := { c with onSpine := spine }
    simp only [DoneAt.item, everywhere, List.nil_append, List.mem_singleton] at member
    subst x
    exact frm.done d
  · rintro node c atNode ⟨F, parent, frm, mem⟩ other _ stored listed
    rw [← atNode] at mem other stored
    obtain ⟨i, spine⟩ := List.mem_iff_getElem?.mp mem
    let d : RanAt F i := { c with onSpine := spine }
    have child := live.returned recent frm parent d other stored.ready
    refine ⟨child.keeps live.silent live.reading.apart roles listed, ?_⟩
    intro before
    rw [← atNode] at before
    have start := (child_start_words ProxyCarry.code_size_ne d.stepped d.entered
      (frm.codes.spine d.node_mem).proxy).1
    exact available_iff.mpr (child.usableEnd live.silent live.reading.apart roles listed (before _ start))

end Blanc.V4.Usdc.Trace

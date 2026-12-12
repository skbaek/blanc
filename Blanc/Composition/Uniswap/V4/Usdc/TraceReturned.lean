import Blanc.Composition.Uniswap.V4.Usdc.TraceRecorded

/-! # USDC rules at a call that returned to a frame in progress

An open parent need not commit. The resumed caller sees either the
successful child's settled storage or its own original storage.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline Blanc.V4.Proof

variable {hist : History} {run items : List Item} {freshAt : Nat} {r : Address}
    {root : TopLevel.Execution} {F : Frame.Run.Node} {i : Nat} {c : RanAt F i}

structure Returned (hist : History) (run : List Item) (root : TopLevel.Execution)
    {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) : Prop extends AtCall hist run c where
  child : succeeded c.made.result = true →
    During hist run (rootNode root) (if entersToken usdc c.made then some c.made else none)
      c.childNode

theorem Returned.rollback (h : Returned hist run root c) (failed : succeeded c.made.result = false) :
    wordsOf usdc c.state.world = wordsOf usdc c.cr.state.world := by
  have undo := (c.rollback_words failed).2 usdc
  have original := (child_start_words ProxyCarry.code_size_ne c.stepped c.entered
    (h.frm.codes.spine c.node_mem).proxy).1
  exact (words_eq_of_storage undo.1).trans original.symm

theorem Returned.restore (h : Returned hist run root c)
    (silent : NoAdmin (rootNode root)) (apart : UsdcSlotsApart hist run r)
    (start : Stored hist run freshAt r (wordsOf usdc c.cr.state.world)) :
    Stored hist run freshAt r (wordsOf usdc c.state.world) := by
  by_cases ok : succeeded c.made.result = true
  · obtain ⟨e, out, same⟩ := c.returned_kept (h.frm.coded c.node_mem) ok
    have node := h.child ok
    rw [words_eq_of_storage same.storage]
    exact ⟨(node.ready silent apart start.ready).2.1 e out,
      fun created _ equal => readsCovered
        (node.covered silent apart start.ready (start.covered created) e out) equal⟩
  rw [h.rollback (Bool.eq_false_iff.mpr ok)]
  exact start

theorem Returned.rules (h : Returned hist run root c) (entry : FrameEntryFacts (rootNode root))
    (silent : NoAdmin (rootNode root)) (apart : UsdcSlotsApart hist run r)
    (recent : root.running.context.block.fork ∈ managerForks) :
    RulesOver usdcBook c.made.start [c.item] c.state.world := by
  refine RulesOver.of_call reads_proxy ?_
    ⟨ProxyWithin.ranAt c h.frm (fun _ => h.wired) h.track apart,
      BalanceQuery.ranAt c h.frm h.wired h.nonadmin h.ordinary⟩ ?_
  · by_cases ok : succeeded c.made.result = true
    · rw [ite_eq_left ok]
      have moves := (movements entry silent apart).movesFrom reads_proxy _ (h.child ok)
      obtain ⟨e, out, same⟩ := c.returned_kept (h.frm.coded c.node_mem) ok
      exact ⟨moves.1, (moves.2 e out).trans (words_eq_of_storage same.storage).symm⟩
    rw [ite_eq_right ok, movesFrom_nil]
    exact ⟨(fun _ mem => nomatch mem), (h.rollback (Bool.eq_false_iff.mpr ok)).symm⟩
  · split
    · rename_i ok
      exact (h.child ok).both silent apart recent
    intro _ _ _ mem
    rw [everywhere] at mem
    exact nomatch mem

theorem Returned.following (h : Returned hist run root c) (ok : succeeded c.made.result = true)
    (seen : ∀ x ∈ everywhere [c.item], x ∈ everywhere items) :
    Following hist run items (rootNode root) c.childNode := by
  have node := h.child ok
  have call : Item.call c.made (did c.child) c.state.world ∈ everywhere items := by
    apply seen
    rw [RanAt.item, ite_eq_left ok, everywhere]
    exact List.mem_cons_self
  refine ⟨node.toKept, node.readyAt, ⟨?_, ?_⟩⟩
  · intro x mem
    apply seen
    rw [RanAt.item, ite_eq_left ok, everywhere, everywhere, List.append_nil]
    exact List.mem_cons_of_mem _ mem
  intro who mutableCall writable
  obtain ⟨made, input, enters, eq⟩ := node.origin who mutableCall writable
  split at eq
  · cases Option.some.inj eq
    exact ⟨_, _, _, input, enters, call⟩
  cases eq

theorem Returned.usableEnd (h : Returned hist run root c)
    (silent : NoAdmin (rootNode root)) (apart : UsdcSlotsApart hist run r)
    (conduct : UsdcRolesSendNothing r items)
    (seen : ∀ x ∈ everywhere [c.item], x ∈ everywhere items)
    (prior : UsdcUsable c.cr.state.world r) : UsdcUsable c.state.world r := by
  by_cases ok : succeeded c.made.result = true
  · obtain ⟨e, out, same⟩ := c.returned_kept (h.frm.coded c.node_mem) ok
    have node := h.following ok seen
    exact readsUsable (node.usable silent apart node.readyAt node.calls conduct prior e out)
      (words_eq_of_storage same.storage)
  exact readsUsable prior (h.rollback (Bool.eq_false_iff.mpr ok))

theorem Returned.keeps (h : Returned hist run root c)
    (silent : NoAdmin (rootNode root)) (apart : UsdcSlotsApart hist run r)
    (conduct : UsdcRolesSendNothing r items)
    (seen : ∀ x ∈ everywhere [c.item], x ∈ everywhere items) :
    ∀ x ∈ everywhere [c.item], Keeps r x := by
  intro x member
  rw [RanAt.item, everywhere, everywhere, List.append_nil] at member
  rcases List.mem_cons.mp member with rfl | inner
  · intro _ prior
    exact h.usableEnd silent apart conduct seen prior
  split at inner
  · rename_i ok
    exact (h.following ok seen).each silent apart conduct x inner
  rw [everywhere] at inner
  exact nomatch inner

end Blanc.V4.Usdc.Trace

import Blanc.Composition.Uniswap.V4.Usdc.TraceRoot

/-! # USDC at the end of a recorded transaction or system call

A successful execution settles the exit storage. On failure the checkpoint
supplies the storage and the committed view contains just the outer call.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline Blanc.V4.Proof

variable {hist : History} {run items : List Item} {r : Address} {root : TopLevel.Execution}

private theorem Current.carry (h : Current hist run root) {P : World → Prop}
    (reads : ReadsUsdc P) (start : P root.running.state.world)
    (success : succeeded root.settled = true →
      ∀ e, root.outcome = .ok e → P e.state.world) : P (settledWorld root) := by
  by_cases ok : Frame.settlementCommits root.frame root.outcome = true
  · obtain ⟨o, gas, meters, w, sub, trail, hs⟩ := Frame.settlementCommits_iff.mp ok
    obtain ⟨e, outcome, settlement⟩ := Except.bind_eq_ok hs
    have settled : root.settled = .ok (.success o gas meters w sub trail) := hs
    rw [settledWorld, settled]
    exact reads (success (by rw [settled]; rfl) e outcome)
      (words_eq_of_storage ((settle_world settlement).2 usdc h.proxy.depositOther).storage)
  rw [settledWorld_of_not_commits (Bool.eq_false_iff.mpr ok)]
  exact reads start h.entry.symm

theorem Current.readyEnd (h : Current hist run root) (silent : NoAdmin (rootNode root))
    (apart : UsdcSlotsApart hist run r) : Ready (wordsOf usdc (settledWorld root)) := by
  refine h.carry (P := fun w => Ready (wordsOf usdc w)) (fun prior same => (congrArg Ready same).mpr prior)
    (by rw [h.entry]; exact h.start) ?_
  intro ok
  have node := h.during ok
  exact (node.ready silent apart node.readyAt).2.1

theorem Current.coveredEnd (h : Current hist run root) (silent : NoAdmin (rootNode root))
    (apart : UsdcSlotsApart hist run r) (start : Covered hist run r root.frame.checkpoint.world) :
    Covered hist run r (settledWorld root) := by
  have prior := readsCovered start h.entry
  refine h.carry readsCovered prior ?_
  intro ok
  have node := h.during ok
  exact node.covered silent apart node.readyAt prior

theorem Current.listed (h : Current hist run root) (ok : succeeded root.settled = true)
    (seen : ∀ x ∈ everywhere [executionDid root], x ∈ everywhere items) :
    Listed items (rootNode root) := by
  refine ⟨fun x mem => seen x (mem_everywhere_executionDid ok mem), ?_⟩
  intro who _ _
  have ctx := (Frame.enterWith_run root.entered).2.1
  refine ⟨(ownCall root).made.call, if succeeded root.settled then did root.run else [],
    settledWorld root, ⟨congrArg CallContext.caller ctx, congrArg CallContext.calldata ctx, rfl⟩,
    h.enters who, seen (executionDid root) ?_⟩
  rw [executionDid, everywhere]
  exact List.mem_cons_self

/-- Availability depends only on the USDC words carried by the block walk. -/
def Available (r : Address) (words : U256 → U256) : Prop :=
  ∀ w, wordsOf usdc w = words → UsdcUsable w r

theorem available_iff {w : World} : Available r (wordsOf usdc w) ↔ UsdcUsable w r :=
  ⟨fun h => h w rfl, fun h _ eq => readsUsable h eq⟩

theorem Current.usableEnd (h : Current hist run root) (silent : NoAdmin (rootNode root))
    (apart : UsdcSlotsApart hist run r) (conduct : UsdcRolesSendNothing r items)
    (seen : ∀ x ∈ everywhere [executionDid root], x ∈ everywhere items)
    (prior : UsdcUsable root.running.state.world r) : UsdcUsable (settledWorld root) r := by
  refine h.carry readsUsable prior ?_
  intro ok
  have node := h.during ok
  exact node.usable silent apart node.readyAt (h.listed ok seen) conduct prior

theorem Current.keeps (h : Current hist run root) (silent : NoAdmin (rootNode root))
    (apart : UsdcSlotsApart hist run r) (conduct : UsdcRolesSendNothing r items)
    (seen : ∀ x ∈ everywhere [executionDid root], x ∈ everywhere items) :
    KeepsUsdcUsable r [executionDid root] := by
  intro made inside after member
  simp only [executionDid, everywhere, List.append_nil, List.mem_cons] at member
  rcases member with same | inner
  · cases same
    intro _ prior
    exact h.usableEnd silent apart conduct seen prior
  split at inner
  · rename_i ok
    have node := h.during ok
    have follow : Following hist run items (rootNode root) (rootNode root) :=
      ⟨node.toKept, node.readyAt, h.listed ok seen⟩
    exact follow.each silent apart conduct _ inner
  rw [everywhere] at inner
  exact nomatch inner

end Blanc.V4.Usdc.Trace

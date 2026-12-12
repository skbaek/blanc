import Blanc.Composition.Uniswap.V4.Usdc.TraceAfterRead
import Blanc.Composition.Uniswap.V4.Usdc.TraceLivePrefix
import Blanc.Composition.Uniswap.V4.Usdc.TraceRollback

/-! # USDC through the start of any tried call

Both a running callee and a call that completed during entry have a prefix.
The latter ends in the caller at the spawning instruction. Its entry preserves
the proxy's words, including when no caller resumes.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline Blanc.V4.Proof

variable {hist : History} {landing : BlockInProgress hist} {root : TopLevel.Execution}
    {freshAt readAt : Nat} {r : Address} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {c : CallTried}

theorem Live.before (live : Live landing root freshAt readAt r)
    (tried : TriedOutside usdc landing tx admitted root c)
    (available : Available r (wordsOf usdc root.running.state.world))
    (roles : UsdcRolesSendNothing r c.before) :
    (FrameEntryFacts (rootNode root) → RulesOver usdcBook landing.world c.before c.made.call.start) ∧
      Stored hist (observed landing root) freshAt r (wordsOf usdc c.made.call.start) ∧
      KeepsUsdcUsable r c.before ∧ UsdcUsable c.made.call.start r := by
  have recent := triedNextRoot_managerFork tried.1
  have prior {site : Frame.Run.Node} (walk : ReachedOutside usdc (rootNode root) c.before site)
      (same : c.made.call.start = site.start.state.world) :
      (FrameEntryFacts (rootNode root) → RulesOver usdcBook landing.world c.before c.made.call.start) ∧
        Stored hist (observed landing root) freshAt r (wordsOf usdc c.made.call.start) ∧
        KeepsUsdcUsable r c.before ∧ UsdcUsable c.made.call.start r := by
    obtain ⟨⟨rules, stored, _⟩, items, usable⟩ := live.prefix recent walk
      (known := c.before) (fun _ mem => mem) roles available
    rw [same]
    exact ⟨rules, stored, fun _ _ _ mem => items _ mem, available_iff.mp usable⟩
  rcases triedInNext_reached (P := fun _ => True) (fun _ _ _ _ _ => trivial)
      trivial tried.1 tried.2 with rfl | ⟨G, child⟩ | ⟨site, done⟩
  · exact prior (.here _) rfl
  · exact prior child.reached child.start
  obtain ⟨earlier, eq, walk⟩ := done.reached
  have seen : ∀ x ∈ everywhere earlier, x ∈ everywhere c.before := by
    intro x mem
    rw [eq]
    exact mem_everywhere_append.mpr (.inl mem)
  obtain ⟨⟨rules, stored, W, _, route, mem⟩, items, usable⟩ := live.prefix recent walk seen roles available
  obtain ⟨f, _, _, step, _, _, start, _⟩ := done.spawn
  have kept := spawn_enteredWorld_kept step done.other (protected_of_code (route.coded mem))
  have same : wordsOf usdc c.made.call.start = wordsOf usdc site.start.state.world := by
    rw [start]
    exact words_eq_of_storage kept.storage
  rw [eq]
  refine ⟨fun entry => (rules entry).append_site (site := site.start) reads_proxy same,
    by rw [same]; exact stored, ?_, usable _ same⟩
  intro made body after member
  rcases mem_everywhere_append.mp member with mem | mem
  · exact items _ mem
  · simp only [everywhere, List.mem_singleton] at mem
    cases mem

theorem Live.toCall (live : Live landing root freshAt readAt r)
    (entry : FrameEntryFacts (rootNode root))
    (entered : ∀ e ∈ landing.pre.executions ++ landing.txs.executions,
      FrameEntryFacts (rootNode e))
    (fresh : FreshAtBlockEnd hist freshAt) (created : UsdcFromCreation hist freshAt)
    (tried : TriedOutside usdc landing tx admitted root c)
    (roles : UsdcRolesSilent hist readAt landing c r) :
    KeepsRulesToCall usdcBook hist freshAt landing c ∧
      Covered hist (observed landing root) r c.made.call.start ∧ KeepsUsdcUsable r c.before ∧ UsdcUsable c.made.call.start r := by
  obtain ⟨rules, stored, kept, usable⟩ := live.before tried (live.available roles)
    (fun _ _ _ member => roles.2.2 _ _ _ (mem_everywhere_append.mpr (.inl member)))
  exact ⟨⟨⟨created.1, fun _ hi later _ => live.reading.rulesInBlock fresh hi later⟩,
    live.rulesEarlier entered, rules entry⟩, stored.covered created, kept, usable⟩

end Blanc.V4.Usdc.Trace

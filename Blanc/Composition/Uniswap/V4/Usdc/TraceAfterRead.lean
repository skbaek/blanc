import Blanc.Composition.Uniswap.V4.Proof.IntegrityInterface
import Blanc.Composition.Uniswap.V4.Usdc.TraceBlocks

/-! # USDC availability from the reading up to the next transaction

The read of the pause flag, the two account words and the supply is the seed.
The role condition applies to each later recorded execution, including the
ones already settled in the block in progress.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline Blanc.V4.Proof

variable {hist : History} {run : List Item} {freshAt readAt i : Nat} {r : Address}
    {landing : BlockInProgress hist} {root : TopLevel.Execution} {c : CallTried}

private theorem available_after_root {roots : List TopLevel.Execution}
    (apart : UsdcSlotsApart hist run r) (roles : UsdcRolesSendNothing r (roots.map executionDid))
    (mem : root ∈ roots) (current : Current hist run root) (silent : NoAdmin (rootNode root))
    (start : Available r (wordsOf usdc root.frame.checkpoint.world)) :
    Available r (wordsOf usdc (settledWorld root)) := by
  refine available_iff.mpr (current.usableEnd silent apart roles ?_ (start _ current.entry))
  intro x hx
  rw [everywhere_roots, List.mem_flatMap]
  exact ⟨root, mem, hx⟩

theorem Reading.available (h : Reading hist run freshAt readAt r)
    (conduct : ∀ b ∈ hist.runs.drop (readAt + 1), UsdcRolesSendNothing r (blockDid b))
    (hi : i < hist.runs.length) (later : readAt ≤ i) :
    Available r (hist.runs[i].post.state.getStorage usdc).get := by
  induction i, later using Nat.le_induction with
  | base =>
    intro w same
    change (w.state.getStorage usdc).get = _ at same
    change UsdcUsableAt w.state r
    simp only [UsdcUsableAt, UsdcOpenAt, usdcWordAt, storageWord, same]
    exact h.read.2.2.2.2.2.choose_spec
  | succ j after ih =>
    have recent := Nat.lt_succ_of_le (h.read.1.trans after)
    have prior := h.before hi recent
    have current := (h.block hi recent prior).2
    have roles := conduct _ (getElem_mem_drop hi (Nat.succ_le_succ after))
    refine (block_storage_carry hist.runs[j + 1] (P := Available r)
      ProxyCarry.code_size_ne ProxyCarry.code_not_designator
      (codePersistsFork_of_mem (h.forks _ (List.getElem_mem hi))) prior.1.proxy
      (fun e mem _ => available_after_root h.apart roles mem (current e mem)
        (h.silent _ hi recent e mem)) ?_).2.1
    rw [← consecutive_block_boundary hist.isHistory j hi]
    exact ih (by omega)

theorem Live.available (live : Live landing root freshAt readAt r)
    (roles : UsdcRolesSilent hist readAt landing c r) :
    Available r (wordsOf usdc root.running.state.world) := by
  rw [live.same]
  have now := live.reading.now
  have current := (live.reading.landing live.earlier).2
  have seed : Available r (hist.now.state.getStorage usdc).get := by
    have existsRead := live.reading.read.2.2.2.2.2.choose
    rw [← isHistory_last_post hist.isHistory (by omega)]
    exact live.reading.available roles.1 _ (by omega)
  exact (body_storage_carry_joined (P := Available r)
    ProxyCarry.code_size_ne ProxyCarry.code_not_designator
    (codePersistsFork_of_mem landing.fork_mem) now.1.proxy landing.preRan landing.txsRan
    (fun e mem _ => available_after_root live.reading.apart roles.2.1 mem (current e mem)
      (live.earlier e mem)) seed).2.1

end Blanc.V4.Usdc.Trace

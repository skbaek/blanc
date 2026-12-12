import Blanc.Composition.Uniswap.V4.Proof.ExecutionFork
import Blanc.Composition.Uniswap.V4.Proof.RulesBodyMoves
import Blanc.Composition.Uniswap.V4.Usdc.TraceLive

/-! # The USDC rules in a recorded block

Every successful root uses its actual fork and the code at its entry.
Failed roots contribute just their settlement. Role restrictions are
needed for availability, independently of the manager's balance rules.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline Blanc.V4.Proof

variable {hist : History} {run : List Item} {freshAt readAt i : Nat} {r : Address}
    {landing : BlockInProgress hist} {root : TopLevel.Execution}

theorem Reading.rulesInBlock (h : Reading hist run freshAt readAt r)
    (fresh : FreshAtBlockEnd hist freshAt) (hi : i < hist.runs.length) (later : freshAt < i) :
    RulesInBlock usdcBook hist.runs[i] := by
  have initial := h.before hi later
  have block := List.getElem_mem hi
  have fork := h.forks _ block
  have codes := (managerCodeFromFresh h.forks fresh i hi later.le).2 later
  have seen := (h.block hi later initial).2
  refine (rulesInBlock_of_roots hist.runs[i] reads_proxy ProxyCarry.code_size_ne
    ProxyCarry.code_not_designator fork initial.1.proxy ?_).2
  intro e mem _
  exact (seen e mem).rules (FrameEntryFacts.ofRoot block mem (codes e mem))
    (h.silent i hi later e mem) h.apart (recordedRoot_managerFork fork mem)

theorem keeps_roots {roots : List TopLevel.Execution}
    (current : ∀ e ∈ roots, Current hist run e)
    (silent : ∀ e ∈ roots, NoAdmin (rootNode e))
    (apart : UsdcSlotsApart hist run r)
    (conduct : UsdcRolesSendNothing r (roots.map executionDid)) :
    KeepsUsdcUsable r (roots.map executionDid) := by
  intro made inside after member
  rw [everywhere_roots, List.mem_flatMap] at member
  obtain ⟨e, mem, seen⟩ := member
  apply (current e mem).keeps (silent e mem) apart conduct _ made inside after seen
  intro x hx
  rw [everywhere_roots, List.mem_flatMap]
  exact ⟨e, mem, hx⟩

theorem Reading.keepsInBlock (h : Reading hist run freshAt readAt r)
    (hi : i < hist.runs.length) (later : freshAt < i)
    (conduct : UsdcRolesSendNothing r (blockDid hist.runs[i])) :
    KeepsUsdcUsable r (blockDid hist.runs[i]) :=
  keeps_roots (h.block hi later (h.before hi later)).2 (h.silent i hi later) h.apart conduct

theorem Live.keepsEarlier (h : Live landing root freshAt readAt r)
    (conduct : UsdcRolesSendNothing r (didSoFar landing)) :
    KeepsUsdcUsable r (didSoFar landing) :=
  keeps_roots (h.reading.landing h.earlier).2 h.earlier h.reading.apart conduct

theorem Live.rulesEarlier (h : Live landing root freshAt readAt r)
    (entered : ∀ e ∈ landing.pre.executions ++ landing.txs.executions,
      FrameEntryFacts (rootNode e)) :
    RulesOver usdcBook (stateWorld hist.now.state) (didSoFar landing) landing.world := by
  have current := (h.reading.landing h.earlier).2
  refine (rulesOver_didSoFar landing reads_proxy ProxyCarry.code_size_ne
    ProxyCarry.code_not_designator h.reading.now.1.proxy ?_).2
  intro e mem _
  exact (current e mem).rules (entered e mem) (h.earlier e mem) h.reading.apart
    (landingRoot_managerFork landing mem)

end Blanc.V4.Usdc.Trace

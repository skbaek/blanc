import Blanc.Composition.Uniswap.V4.Usdc.CreationReadings
import Blanc.Composition.Uniswap.V4.Usdc.TraceBlocks
import Blanc.Uniswap.V4.Proof.SolvencyByRulesCallProof

/-! # Solvency with USDC permits and signed transfers

The recovery exclusion ends with the deployment block. After that block
`manager_cannot_sign` rules out both signature paths in the deployed code.
The block history suffices here. There is no proposed withdrawal, recipient
conduct, or assumption that a transfer will go through.
-/

namespace Blanc.V4.Usdc.Books

open Jaune Blanc.Chain Blanc.V4.Headline ProxyWindows

/-- The unchanged admin nonce at the tip rules out admin calls in the suffix. -/
private theorem reading_after_creation {full : History} {n0 readAt : Nat} {r : Address}
    (obs : CreationObservations full n0)
    (nonce : (full.now.state.get usdcAdmin).nonce = 3) :
    let hist := fromBlock full (proxyTo - n0) obs.covers.2
    UnderManagerForks hist →
    UsdcRead Blanc.Lift.Usdc.Proxy.code Blanc.Lift.Usdc.Impl.code Blanc.Lift.Usdc.Lib.code
      hist 0 readAt r →
    UsdcSlotsApart hist [] r → Trace.Reading hist [] 0 readAt r := by
  intro hist forks read apart
  obtain ⟨first, atFirst⟩ := List.getElem?_eq_some_iff.mp
    (fromBlock_first full (proxyTo - n0) obs.covers.2)
  have initial : KeptAs usdcAdmin 3 ByteArray.empty hist.runs[0].post.state := by
    refine (congrArg (fun b : Block.Run full.cfg =>
      KeptAs usdcAdmin 3 ByteArray.empty b.post.state) atFirst).mpr ?_
    exact ⟨UInt64.toNat_inj.mp obs.adminNonces.2.1.choose_spec, obs.adminNonces.2.2.choose_spec⟩
  have quiet := usdc_admin_history forks first (by decide : (3 : UInt64) ≠ 0) initial
  have unchanged : ¬ (3 : UInt64) < (hist.now.state.get usdcAdmin).nonce := by
    rw [show (hist.now.state.get usdcAdmin).nonce = 3 from nonce]
    exact lt_irrefl _
  have callers := (quiet.resolve_left unchanged).2
  exact ⟨forks, read, apart, fun i hi later e mem =>
    Trace.noAdmin_of_callers (callers i hi later e mem)⟩

/-- For USDC the signature premise is explicit and concerns only the history
from the seed through the block that created the manager. The observation can
be any locked world covered by the manager's solvency theorem. -/
theorem CreationObservations.solvent {full : History} {n0 readAt later : Nat}
    {r : Address} {seen : World} (obs : CreationObservations full n0)
    (sig : NoManagerRecovery full n0) (nonce : (full.now.state.get usdcAdmin).nonce = 3) :
    let hist := fromBlock full (proxyTo - n0) obs.covers.2
    FreshAtBlockEnd hist 0 →
    UsdcRead Blanc.Lift.Usdc.Proxy.code Blanc.Lift.Usdc.Impl.code Blanc.Lift.Usdc.Lib.code
      hist 0 readAt r →
    UsdcSlotsApart hist [] r →
    0 < later → ObservedIn hist later seen → Locked seen →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      NoSlotCollision hist (listedPre usdc holders positions) →
      Solvent usdcToken seen holders positions := by
  intro hist fresh read apart after observed locked
  obtain ⟨forks, created⟩ := CreationReadings.manager_books ⟨obs, sig⟩
  have reading := reading_after_creation obs nonce forks read apart
  exact v4_solvent_by_rules_headline_native hist forks usdcBook 0 later seen fresh after
    observed locked ⟨created.1, fun _ hi past _ => reading.rulesInBlock fresh hi past⟩

end Blanc.V4.Usdc.Books

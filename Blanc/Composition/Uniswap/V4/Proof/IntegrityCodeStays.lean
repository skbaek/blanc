import Blanc.Composition.Uniswap.V4.Proof.IntegrityCodeHeld

/-!
# C1: every call that runs as the position manager runs its code (goal `blanc-uniswap-line-v1`)

`codeStaysStatement` and `codeStaysInSpanStatement`. Each top-level call of a block after the
position manager's fresh block, and of the block in progress, is a frame of `CodeHeldFrame` for
the position manager (`posmCodeFromFresh`, `posmLanding_rootCode`, `execution_posmHeld`, with the
entered facts of recorded roots). `CodeHeldFrame.tried_calls_code` then carries it through the
call tree: a `CALL` or `STATICCALL` to the address runs the code the account holds; a
`DELEGATECALL` or `CALLCODE` keeps its sender's address, so it reaches the address only from a
frame running the position manager's code, which sends no `CALLCODE` and delegates only to its
own address (`PosmDelegatesToSelf`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- `PosmDelegatesToSelf` is `DelegatesToSelfAs` for the position manager. -/
theorem posm_delegatesToSelfAs (dts : PosmDelegatesToSelf) : DelegatesToSelfAs Posm.addr Posm.code :=
  fun F hr hc he hn => dts F ⟨beq_iff_eq.mpr hr, hc, he, hn⟩

/-- **C1, proved.** -/
theorem codeStaysStatement : CodeStaysStatement := by
  intro dts hist freshAt posmFreshAt readAt forks placed _ blk member
  obtain ⟨n, hn, later, rfl⟩ := exists_getElem_of_mem_drop member
  have roots := (posmCodeFromFresh forks placed.1.2 n hn (by omega)).2 (by omega)
  intro made inside after hm
  obtain ⟨root, inBody, inRoot⟩ := mem_everywhere_blockDid.mp hm
  have code := roots root inBody
  have entered : root.running.Entered :=
    (hist.executions_run_entered root (List.mem_flatMap_of_mem (List.getElem_mem hn) inBody)).2
  exact root_calls_code Posm.code_size_ne Posm.code_not_designator (posm_delegatesToSelfAs dts)
    ⟨code.entry, code.executes, entered, code.noStateGas⟩ made inside after inRoot

/-- **C1 over the withdrawal's block, proved.** -/
theorem codeStaysInSpanStatement : CodeStaysInSpanStatement := by
  intro dts _ hist freshAt posmFreshAt readAt held ask landing tx admitted execution forks read sends run
    _ _
  have dts' := posm_delegatesToSelfAs dts
  obtain ⟨landingCode, rootsCode⟩ := posmLanding_rootCode forks read.1.1.2 landing
  have entries := landing_rootsOK landing
  intro made inside after hm
  rcases mem_everywhere_append.mp hm with inSoFar | inAttempt
  · obtain ⟨root, member, inRoot⟩ := mem_everywhere_executions inSoFar
    have code := rootsCode root member
    exact root_calls_code Posm.code_size_ne Posm.code_not_designator dts'
      ⟨code.entry, code.executes, (entries root member).entered, code.noStateGas⟩ made inside after inRoot
  · have held := execution_posmHeld sends.2.2.1 landingCode run
    rw [attempt, CallMade.attempt, everywhere, everywhere, List.append_nil] at inAttempt
    rcases List.mem_cons.mp inAttempt with here | inKept
    · cases here
      intro recipient
      change execution.frame.message.context.code = Posm.code
      rw [← execution_context]
      exact held.executes (by rw [execution_context]; exact recipient)
    · obtain ⟨inside', inTried⟩ := mem_everywhere_keeping Lp.Ours _ inKept
      exact held.tried_calls_code Posm.code_size_ne Posm.code_not_designator dts' made inside' after inTried

end Blanc.V4.Proof

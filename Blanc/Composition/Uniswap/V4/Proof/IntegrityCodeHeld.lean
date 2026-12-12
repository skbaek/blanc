import Blanc.Uniswap.V4.Proof.IntegrityCodeHeldCalls
import Blanc.Composition.Uniswap.V4.Proof.IntegritySpanBlocks

/-!
# C1a: the position manager's code is held wherever a call starts (goal `blanc-uniswap-line-v1`)

`posmCodeHeldStatement` and `posmCodeHeldInSpanStatement`. Under the forks code persists under
(Cancun through BPO2), an account holding nonempty code that is no EIP-7702 designator keeps it
over every body operation (`stepRun_code_cancun`: `SELFDESTRUCT` deletes only an account created
in the same transaction, a creation never lands on an account with code, and an authorization
whose authority holds such code is skipped), and every top-level call a body operation enters
starts with it (`stepRun_root_code`). From the position manager fresh at the end of block
`posmFreshAt` this carries to every root of a later block (`posmCodeFromFresh`) and of the block
in progress (`posmLanding_rootCode`); inside a root, every call starts with the code held where
the root's code started (`root_call_start_code`, `tried_call_start_code`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **One block keeps the position manager's code** under a fork code persists under, and each
of its top-level calls starts with it. -/
theorem posmCode_block {cfg : ChainConfig} (block : Block.Run cfg) (hf : CodePersistsFork block.fork)
    (initial : block.parent.state.getCode Posm.addr = Posm.code) :
    block.post.state.getCode Posm.addr = Posm.code ∧
      ∀ root ∈ block.body.executions, RootCodeAt root Posm.addr Posm.code := by
  refine carryBlock (At := fun state => state.getCode Posm.addr = Posm.code)
    (Seen := fun root => RootCodeAt root Posm.addr Posm.code) block initial ?_
  intro before op record after accepted code
  have hn : (initBlockContext block.fork block.parent block.block.header).rules.stateGas = none := hf.1
  have honly : (initBlockContext block.fork block.parent block.block.header).rules.settlement.selfdestructOnlyCreated
      = true := hf.2
  exact ⟨(stepRun_code_cancun Posm.code_size_ne Posm.code_not_designator hn honly code accepted).1,
    fun root entered => stepRun_root_code Posm.code_size_ne Posm.code_not_designator hn code accepted entered⟩

/-- **The position manager's code persists from its fresh block**, at every later block end, and
every top-level call of a later block starts with it. -/
theorem posmCodeFromFresh {hist : History} (forks : UnderManagerForks hist) {k : Nat}
    (fresh : PosmFreshAtBlockEnd hist k) :
    ∀ n (hn : n < hist.runs.length), k ≤ n →
      hist.runs[n].post.state.getCode Posm.addr = Posm.code ∧
        (k < n → ∀ root ∈ hist.runs[n].body.executions, RootCodeAt root Posm.addr Posm.code) := by
  obtain ⟨hk, freshState⟩ := fresh
  exact (carryHistoryFromEnd (At := fun state => state.getCode Posm.addr = Posm.code)
    (Seen := fun root => RootCodeAt root Posm.addr Posm.code) hist.isHistory
    (fun block recorded => posmCode_block block (codePersistsFork_of_mem (forks block recorded)))
    k hk freshState.1).2

/-- **C1a, proved.** -/
theorem posmCodeHeldStatement : PosmCodeHeldStatement := by
  intro hist freshAt posmFreshAt readAt forks placed blk member
  obtain ⟨n, hn, later, rfl⟩ := exists_getElem_of_mem_drop member
  have roots := (posmCodeFromFresh forks placed.1.2 n hn (by omega)).2 (by omega)
  intro made inside after hm
  obtain ⟨root, inBody, inRoot⟩ := mem_everywhere_blockDid.mp hm
  exact root_call_start_code Posm.code_size_ne (roots root inBody).entry made inside after inRoot

/-- **The position manager's code in the block in progress**: held where the block's next
transaction lands, and by each of the block's top-level calls so far where its code starts. -/
theorem posmLanding_rootCode {hist : History} (forks : UnderManagerForks hist) {posmFreshAt : Nat}
    (fresh : PosmFreshAtBlockEnd hist posmFreshAt) (landing : BlockInProgress hist) :
    landing.state.getCode Posm.addr = Posm.code ∧
      ∀ root ∈ landing.pre.executions ++ landing.txs.executions, RootCodeAt root Posm.addr Posm.code := by
  have fork := codePersistsFork_of_mem landing.fork_mem
  have joined := runRecorded_joined landing.preRan landing.txsRan
  obtain ⟨hk, freshState⟩ := fresh
  have now := (isHistory_code_cancun hist.isHistory (fun r member => codePersistsFork_of_mem (forks r member))
    Posm.code_size_ne Posm.code_not_designator posmFreshAt hk freshState.1).2
  obtain ⟨finalCode, seen⟩ := carryBody (At := fun state => state.getCode Posm.addr = Posm.code)
    (Seen := fun root => RootCodeAt root Posm.addr Posm.code)
    (fun accepted code => ⟨(stepRun_code_cancun Posm.code_size_ne Posm.code_not_designator fork.1 fork.2
        code accepted).1,
      fun root entered => stepRun_root_code Posm.code_size_ne Posm.code_not_designator fork.1 code accepted
        entered⟩)
    joined now
  refine ⟨finalCode, fun root member => seen root ?_⟩
  rw [← executions_joined] at member
  exact member

/-- **The withdrawal's own call is a frame of `CodeHeldFrame` for the position manager**: it
starts with the position manager's code and runs it if it is sent to the position manager. -/
theorem execution_posmHeld {hist : History} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    (admits : AdmittedNext landing tx admitted)
    (landingCode : landing.state.getCode Posm.addr = Posm.code)
    (run : IsRunAs landing tx admitted execution) :
    CodeHeldFrame Posm.addr Posm.code ⟨execution.running, execution.outcome, execution.run⟩ := by
  have entered := (execution_rootEntry admits run).entered
  obtain ⟨prep, f, ⟨hp, refund, framed⟩, entry⟩ := run
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  have stored := prepared_call_code Posm.code_size_ne Posm.code_not_designator noGas landingCode hp framed entry
  obtain ⟨inputCode, inputBlock, atInput⟩ := transaction_prepare_code Posm.code_size_ne landingCode hp
  obtain ⟨-, hmsg, -, hblock⟩ := prepare_code_noStateGas Posm.code_size_ne Posm.code_not_designator
    (by rw [inputBlock]; exact noGas) inputCode atInput framed
  obtain ⟨running, he, rfl⟩ := Frame.topLevelExecution?_eq_some entry
  have hctx := (Frame.enterWith_run he).2.1
  refine ⟨stored, fun hr => ?_, entered, ?_⟩
  · change running.context.recipient = Posm.addr at hr
    change running.context.code = Posm.code
    rw [hctx] at hr ⊢
    exact hmsg hr
  · change running.context.block.rules.stateGas = none
    rw [hctx, hblock, inputBlock]
    exact noGas

/-- **C1a over the withdrawal's block, proved.** -/
theorem posmCodeHeldInSpanStatement : PosmCodeHeldInSpanStatement := by
  intro _ hist freshAt posmFreshAt readAt held ask landing tx admitted execution forks read sends run
  obtain ⟨landingCode, rootsCode⟩ := posmLanding_rootCode forks read.1.1.2 landing
  intro made inside after hm
  rcases mem_everywhere_append.mp hm with inSoFar | inAttempt
  · obtain ⟨root, member, inRoot⟩ := mem_everywhere_executions inSoFar
    exact root_call_start_code Posm.code_size_ne (rootsCode root member).entry made inside after inRoot
  · have entryCode := (execution_posmHeld sends.2.2.1 landingCode run).stored
    rw [attempt, CallMade.attempt, everywhere, everywhere, List.append_nil] at inAttempt
    rcases List.mem_cons.mp inAttempt with h | inKept
    · cases h
      exact entryCode
    · obtain ⟨inside', inTried⟩ := mem_everywhere_keeping Lp.Ours _ inKept
      exact tried_call_start_code Posm.code_size_ne execution.run entryCode made inside' after inTried

end Blanc.V4.Proof

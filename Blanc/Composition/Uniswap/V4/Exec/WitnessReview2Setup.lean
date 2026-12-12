import Blanc.Composition.Uniswap.V4.Exec.WithdrawalCheck
import Blanc.Composition.Uniswap.V4.Exec.WitnessAdditions
import Blanc.Uniswap.V4.Exec.WitnessHistory

/-! # Shared setup for the signed withdrawal witnesses -/

namespace Blanc.V4.Witness.Withdrawal

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Exec Blanc.V4.Headline

/-- The recipient: a plain account that has sent a transaction. -/
def recipientR : Address := Nat.toAddress 0xc0ffee00

def withAccount (w : World) (a : Address) (nonce bal : Nat) (code : ByteArray) : World :=
  ⟨w.state.insert a ⟨nonce.toUInt64, bal.toU256, storageOf [], code⟩, w.transientStorage, w.storageWrites⟩

/-! ### The token's rule book (balances only; the allowance is not read here) -/

/-- The harness token, which keeps the balance of `a` at its storage slot `a`. The same as
`Exec/WitnessKit.lean`'s `slotToken token`, stated here because importing that module would
rebuild the manager's creation certificate (eleven modules, two of them heavy) for eight lines. -/
def tokenT : Token where
  addr := token
  addr_ne_zero := by decide
  reads := [token]
  balance w a := ((w.state.get token).storage.get a.toU256.toNat.toU256).toNat
  balance_lt _ _ := U256.toNat_lt _
  balance_local w w' h := by
    funext a
    rw [h token (List.mem_singleton_self _)]

def tokenBook : RuleBook where
  token := tokenT
  allowanceReads := [token]
  allowance _ _ _ := 0
  allowance_local _ _ _ := rfl

def books : RuleBooks := ⟨tokenBook, tokenBook⟩

/-! ### The block the withdrawals land in -/

def txBlock : BlockContext :=
  let b := Exec.block
  { b with
    blockHashes := [(1 : Nat).toU256]
    parentBeaconBlockRoot := (2 : Nat).toU256
    coinbase := Nat.toAddress 0xc01b
    baseFeePerGas := 7 }

def chainOf (σ : State) : BlockChain := ⟨[⟨parentHeader, [], [], []⟩], σ, 1⟩

/-- The empty history at `σ`. -/
def histOf (σ : State) : History := History.empty mainnetChainConfig (chainOf σ)

/-- **A block in progress on `hist`**, its system calls run and no transaction yet. -/
def landingWithBlock (hist : History) (block : BlockContext) : Except String (BlockInProgress hist) :=
  if hf : block.fork ∈ managerForks then
    if hg : block.gasLimit < 2 ^ 63 then
      match hp : Body.runRecorded block (.init hist.now.state) (Body.preExecutionOperations block) with
      | .ok pre =>
        match ht : Body.runRecorded block pre.final (Jaune.Body.transactionOperations []) with
        | .ok txs => .ok ⟨block, hf, hg, pre, hp, [], txs, ht⟩
        | .error _ => .error "the empty transaction list did not run"
      | .error _ => .error "the system calls failed"
    else .error "gas limit"
  else .error "fork"

/-- The original withdrawal fixture's block context. -/
def landingOf (hist : History) : Except String (BlockInProgress hist) := landingWithBlock hist txBlock

/-- **A transaction admitted and run as the block's next**, with its execution and the evidence of
`AdmittedNext`, `Ran` and `IsRunAs` for it. -/
structure TxRun {hist : History} (landing : BlockInProgress hist) (tx : Jaune.Transaction) where
  admitted : Transaction.Admitted
  admittedNext : AdmittedNext landing tx admitted
  execution : TopLevel.Execution
  ran : Ran landing tx execution
  isRun : IsRunAs landing tx admitted execution
  post : State
  gasUsed : Nat

def runTx {hist : History} (landing : BlockInProgress hist) (tx : Jaune.Transaction) :
    Except String (TxRun landing tx) :=
  match ha : Transaction.admit landing.block landing.state landing.txs.final.toBlockOutput tx
      landing.earlier.length with
  | .error _ => .error "not admitted"
  | .ok adm =>
    match hr : Transaction.run landing.block landing.state landing.txs.final.toBlockOutput tx
        landing.earlier.length with
    | .error _ => .error "did not run"
    | .ok (run, bout) =>
      match he : run.messageResult.execution? with
      | none => .error "no execution"
      | some e =>
        .ok ⟨adm, ha, e, ⟨run, bout, hr, he⟩, isRun_of_ran ha ⟨run, bout, hr, he⟩, run.state,
          run.gasSettlement.gasUsed⟩

def gasTx : Nat := 3000000

def withdrawalTx (σ : State) (data : Bytes) (dst : Address := Posm.addr) : Jaune.Transaction :=
  signedTx (σ.get testEOA).nonce.toNat gasTx dst 0 data useTip useMaxFee

/-! ### Reading -/

def check := Additions.check

/-- What the owner reads of position `t` in state `s`. -/
def holdingAt (s : State) (t : U256) : Holding :=
  ⟨t, Lp.ownerAt s t, Lp.poolKeyAt s t, Lp.liquidityAt s t, Lp.hasSubscriberAt s t⟩

def L : Nat := 10 ^ 18
def askL (m : Nat) : AddAsk := Additions.askOf L m m []
def big : Nat := 10 ^ 30

def mintTo (w : World) (lo hi : TickIndex) (owner : Address) : IO World := do
  let r ← Additions.runAdd w (.mint Additions.keyA lo hi owner) (askL big) Additions.paySettling
  pure (nextTx r.after)

def swapOn (w : World) (zeroForOne : Bool) : IO World :=
  Additions.sessionOn w [mgr (callSwap Additions.keyA zeroForOne (-(10 ^ 16))
    (Blanc.CL.TickMath.sqrtPriceAtTick (if zeroForOne then -6000 else 6000))) (delta := true)]

end Blanc.V4.Witness.Withdrawal

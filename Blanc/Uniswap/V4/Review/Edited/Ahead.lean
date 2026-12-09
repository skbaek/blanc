import Blanc.Uniswap.V4.Withdrawal

/-!
# EDITED COPY of the block in progress, with each field explained

For the Uniswap v4 restatement (user, 2026-12-07: every definition a headline reaches has at most
nine parts, each with a short meaning). `Blanc.V4.Lp.Ahead` has seven fields and no field is
explained. This copy has the same fields in the same order, each with its meaning, under a name
that says what it is (`BlockInProgress`), and is turned into the original by
`BlockInProgress.toLp`.

**To adopt**: rename `Blanc.V4.Lp.Ahead` to `BlockInProgress` in
`Blanc/Uniswap/V4/Withdrawal.lean`, add the field comments, and drop this file.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4

/-- **A block in progress on the history**: a block under one of the manager's forks, whose system
calls before its transactions, and its first transactions, have run from the state the history
ends in. A transaction starts at such a point wherever it lands in its block. -/
structure BlockInProgress (hist : History) where
  /-- The block: its number, time, fork and the rest of its context. -/
  block : BlockContext
  /-- It is under one of the manager's forks. -/
  fork_mem : block.fork ∈ managerForks
  /-- The system calls the block makes before its transactions. -/
  pre : Body.Phase
  /-- They ran from the state the history ends in. -/
  preRan : PreRoots block hist.now.state pre
  /-- The transactions already in the block. -/
  earlier : List Jaune.Transaction
  /-- What those transactions did. -/
  txs : Body.Phase
  /-- They ran in order, after the system calls. -/
  txsRan : txs.Ran block pre.final (Jaune.Body.transactionOperations earlier)

/-- It is the original's data. -/
def BlockInProgress.toLp {hist : History}
    (landing : BlockInProgress hist) : Blanc.V4.Lp.Ahead hist :=
  ⟨landing.block, landing.fork_mem, landing.pre, landing.preRan, landing.earlier, landing.txs,
    landing.txsRan⟩

/-- **The state where the block's next transaction starts.** -/
def BlockInProgress.state {hist : History}
    (landing : BlockInProgress hist) : State := landing.txs.final.state

/-- **The world where the block's next transaction starts.** -/
def BlockInProgress.world {hist : History}
    (landing : BlockInProgress hist) : World := stateWorld landing.state

/-- The state is the original's. -/
theorem BlockInProgress.state_toLp {hist : History}
    (landing : BlockInProgress hist) : landing.toLp.state = landing.state := rfl

end Blanc.V4.Headline

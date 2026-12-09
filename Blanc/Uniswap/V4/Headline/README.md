# Uniswap v4: the statements, and where each stands

This directory holds every current statement of the Uniswap v4 goal, one file per subject. It is
the only place they are stated. The vocabulary they read is in the files beside this directory
(`Layout.lean`, `Ledger.lean`, `Solvency.lean`, `FeeAccrual.lean`, `RuleBook.lean`,
`Withdrawal.lean`); proofs are in `Proof/`.

Statements and definitions are under revision and proof work is halted until they are settled. A
proof that a revision breaks is left broken and listed here.

| Statement | File | Standing | Proof |
|---|---|---|---|
| `v4_solvent_ether_headline` | `Solvency.lean` | approved 2026-12-04; shown as an enabling result | `Proof/SolvencyEtherProof.lean`, not rebuilt since the move |
| `v4_solvent_given_honesty` | `Solvency.lean` | internal step | `Proof/SolvencyTokenProof.lean`, not rebuilt since the move |
| `v4_solvent_by_rules_headline` | `SolvencyByRules.lean` | approved 2026-12-04; restructured 2026-12-07 without change of meaning; shown as an enabling result | `Proof/SolvencyByRulesCallProof.lean`, **broken**: written against the definitions before the restructure (`blockMoves`, the shape of `IsManagerCall`) |
| `v4_fee_growth_accrues`, `v4_fees_accrue_by_range` | `FeeAccrual.lean` | internal steps | `Proof/FeeAccrualProof.lean`, not rebuilt since the move |
| `v4_fees_owed_headline` | `FeesOwed.lean` | approved 2026-12-05; its derivation under the situated-reasoner test is owed | `Proof/FeesOwedProof.lean`, not rebuilt since the move |
| `v4_withdraws_headline` | `Withdrawal.lean` | the user took the current form on 2026-12-10 "unless there is a special reason that the current form is unusable"; two such reasons were found the same day (next section); **not approved, awaiting the user** | none. The walk of the position manager's code (`Proof/Withdrawal*.lean`) was written toward the earlier statements |
| `weth_behaves`, `usdc_behaves` | `TokenTheorems.lean` | first drafts | none |
| call-level withdrawal | not stated | planned first; waits on the first defect below, since it needs the same view of a run | none |
| `v4_position_untouched_headline` | `Integrity.lean` | first draft, 2026-12-10: nobody but an account that may act on a position changes it | none |
| `v4_no_new_actor_headline` | `Integrity.lean` | first draft, 2026-12-10: nobody new may act on a position unless its owner's side lets them, or the owner signed | none |
| integrity, "a move does what it asks", for additions | not stated | not drafted: an addition is paid through Permit2, which has no vocabulary here | none |

## Two defects found in `v4_withdraws_headline` (2026-12-10)

Both are in the statement as it stands. Neither is fixed; the fixes are the user's to decide.

1. **It is false for a token that refuses the payment.** What is asked of outside code inside the
   transaction (`TokenPaysOut`, `EtherPaysOut`, the third part of `LeftAloneThroughout`, the third
   part of `KeepsRules`, `BelowLimit`) is asked of the calls listed in `rootDid execution`. That
   record lists what a call's code did only when the call succeeded
   (`Blanc/Chain/HistoryFrames.lean`, `did` and `rootDid`). If a token reverts on the manager's
   `transfer`, the take fails, the withdrawal fails, and the record of the transaction is the
   top-level call alone. Every premise about the transaction is then true with nothing to be about,
   and `Withdrawn` is false. The premises need a record of the run that also lists what failed
   calls did. The record as it is suits the safety statements, which speak of what was kept.
2. **A caller at the zero address is not covered.** The position manager lets a caller at the zero
   address act on any position with no approved address. `Lp.ApprovedOrOwner` leaves the zero
   address out, so `LeftAlone` does not cover its calls, and a transaction whose sender is the zero
   address could remove the liquidity first. The integrity statements carry the premise that no
   call reaches the position manager from the zero address (`NoCallFromZero`, virtually certain);
   the withdrawal statement needs the same.

"Not rebuilt since the move" means the proof file was moved here from `Review/` with only its
imports rewritten, and has not been elaborated on this branch since. Its imports resolve.

## The Jaune this branch builds against

The branch pins Jaune at `127729c` on Jaune's branch `claude/blanc-uniswap-line-v1` (worktree
`~/jaune/.worktrees/v4-jaune-surgery`), which is Blanc `main`'s pin `eadc6fc` plus this goal's changes to
Jaune. A change to Jaune is made there, pushed, and the pin here moved in the same sitting. So far:

- `62f4c6f`: the field `message` of `Transaction.Result` and `SystemCall.Result` is `messageResult`.
- `f4b77fa`: `Frame.TopResult` is gone. `Frame.runTop` returns the settled `Frame.Result`, and
  `TopLevel.Result.frame` holds it directly. The machine a top-level frame enters with is no longer
  stored; `Frame.topLevelExecution?` computes the code root from the frame. Blanc's `Lp.topRoot` is
  replaced by it.
- `9b02094`: `Body.Prefix`, what a block body has produced after some of its operations, is
  `Body.InterimResult`; `Block.Commitments.ofPrefix` is `Block.Commitments.ofInterimResult`; the modules
  `Jaune.Run.Prefix` and `Jaune.Run.PrefixFacts` are `Jaune.Run.InterimResult` and
  `Jaune.Run.InterimResultFacts`. A rename only; every use in Blanc is renamed with it.
- `b81bc70`: `Body.runRecorded` returns the structure `Body.RecordedResult` (the per-operation
  records and the interim result at the end) in place of a bare pair. `Body.Phase`, `Body.Phase.Ran`,
  `PreRoots` and `RequestRoots` are gone; `BlockInProgress` in `Withdrawal.lean` states its two runs as
  `Body.runRecorded … = .ok …` directly.
- `4052e0c`: `Root` has three fields: the frame, the machine at the first instruction of the called
  code, and the equation saying that entering the frame from its checkpoint gives that machine. A
  `Root` can no longer pair a frame with an unrelated run. `Root.outcome` and `Root.run` are computed
  from the machine. `Root.ofEntry` takes the equation. Blanc's unused `Lp.root`, which built a root
  from a nested call's entry, is deleted.
- `127729c`: `Root` is `TopLevel.Execution`: one top-level message call that ran code. With it,
  `Frame.enteredRoot` is `Frame.topLevelExecution?`, the `enteredRoot` of a top-level result and of an
  operation result is `execution?`, every `roots` is `executions`, and the module
  `Jaune.FrameRun.EnteredRoots` is `Jaune.FrameRun.EnteredExecutions`. A rename only; the entries above
  are written with the new names. Blanc's own names that say "root" for the same thing (`rootPoints`,
  `rootDid`, `RootCodeAt`, binders named `root`) are not renamed.

Blanc records its Jaune pin in four more places that a gate checks at landing
(`python3 scripts/report-pin-readers.py` lists them). They still name `eadc6fc` and are brought up
once, when the branch lands.

## Proof files that do not elaborate

Nothing under `Proof/` has been rebuilt since the moves, and the Jaune change `f4b77fa` breaks these
19 files, which name the removed structure or its fields (`top.root`, `top.result`):

- `Blanc/Chain/`: `CodeHistoryConstructor`, `CodeHistoryEffects`, `CodeHistoryTop`,
  `CodeHistoryTopSuffix`, `PointPairs`, `RecipientsFacts`, `Rollback`, `RootCallerCode`,
  `ScanFramesFacts`, `ScanRollback`, `ScanUndoPlaces`, `ScanWindow`, `StaticSubtree`,
  `WordsHistorySettlement`;
- `Blanc/Uniswap/V4/Proof/`: `EtherNextRoot`, `NextWorldsOuterRoot`, `OuterReturnLockRoot`,
  `SolvencyEtherProof`, `SolvencyTokenProof`.

Every proof file that imports one of them is blocked behind it, so the proof table above should be
read as: no native proof builds at present. The files the statements import were repaired
(`Blanc/Chain/History`, `HistoryFrames`, `Ether`, `SpineBridgeFacts`) and build.

`Exec/WitnessFees.lean` runs the two fee statements' definitions on the executed witness; it builds
under the present pin.

`SurfaceCheck.lean` defines the machine check of what a statement reaches; `SolvencyChecks.lean`
runs it on the solvency statements. The other files run it on their own statement.

Still in the vocabulary files, and no longer current: the earlier statements over the point list
(`v4_solvent`, `v4_solvent_ether`, `v4_ledger_token`, `v4_ledger_ether`, `v4_fees_accrue`,
`v4_rule_book_execution`, `v4_solvent_by_rules`). They were rescinded on 2026-12-04. They are
still pinned by `scripts/statement-freeze/uniswap-v4/` and used by files under `Proof/`, `Exec/`
and `Instance.lean`, so removing them is a separate step.

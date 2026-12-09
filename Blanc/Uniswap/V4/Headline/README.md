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
| `v4_withdraws_headline` | `Withdrawal.lean` | under review; final approval pending | none. The walk of the position manager's code (`Proof/Withdrawal*.lean`) was written toward the earlier statements |
| `weth_behaves`, `usdc_behaves` | `TokenTheorems.lean` | first drafts | none |
| call-level withdrawal | not stated | planned first | none |
| integrity | not stated | last | none |

"Not rebuilt since the move" means the proof file was moved here from `Review/` with only its
imports rewritten, and has not been elaborated on this branch since. Its imports resolve.

`SurfaceCheck.lean` defines the machine check of what a statement reaches; `SolvencyChecks.lean`
runs it on the solvency statements. The other files run it on their own statement.

Still in the vocabulary files, and no longer current: the earlier statements over the point list
(`v4_solvent`, `v4_solvent_ether`, `v4_ledger_token`, `v4_ledger_ether`, `v4_fees_accrue`,
`v4_rule_book_execution`, `v4_solvent_by_rules`). They were rescinded on 2026-12-04. They are
still pinned by `scripts/statement-freeze/uniswap-v4/` and used by files under `Proof/`, `Exec/`
and `Instance.lean`, so removing them is a separate step.

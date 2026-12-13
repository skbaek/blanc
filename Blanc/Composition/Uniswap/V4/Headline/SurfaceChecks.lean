import Blanc.Uniswap.V4.Headline.SolvencyByRules
import Blanc.Uniswap.V4.Headline.FeesOwed
import Blanc.Composition.Uniswap.V4.Headline.TokenTheorems
import Blanc.Composition.Uniswap.V4.Headline.WithdrawalVia
import Blanc.Composition.Uniswap.V4.Headline.Integrity
import Blanc.Composition.Uniswap.V4.Headline.IntegrityAdditions
import Blanc.Composition.Uniswap.V4.Headline.Conduct
import Blanc.Composition.Uniswap.V4.Headline.IntegrityRemovals
import Blanc.Composition.Uniswap.V4.Headline.WithdrawalPays
import Blanc.Composition.Uniswap.V4.Headline.WithdrawalByKey
import Blanc.Composition.Uniswap.V4.Headline.WithdrawalTx

/-!
# The newer statements: what they reach of Jaune's record of one call's execution

`Headline/SolvencyChecks.lean` pins, for the two solvency statements, which of Jaune's names for the
record of a run a statement reaches: the record itself (`Frame.Run`, with how a caller resumes), a
top-level call (`TopLevel.Execution`), and how a block's top-level calls are collected. This file
pins the same list for every statement drafted since. The file fails if any list changes, so a
statement cannot start to reach another part of the machine's record unnoticed.

Whether a statement's surface is clean (`#assert_surface_clean`) is checked in the file that holds
the statement.
-/

/-! Over a block's calls: the statements that range over what whole blocks did. -/

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_solvent_by_rules_headline

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_fees_owed_headline

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_fees_accrue_undisturbed

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_position_kept_headline

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_adds_as_asked_headline

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_conduct_gives_kept

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_conduct_gives_undisturbed

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_removes_as_asked_headline

/-! With a block in progress: the statements about a transaction or a call in the next block reach one
more name, the executions of the transactions already in that block. -/

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Body.RecordedResult.executions Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_withdraws_in_call_headline

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Body.RecordedResult.executions Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_withdraws_through_safe

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Body.RecordedResult.executions Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_withdraws_through_alm_proxy

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Body.RecordedResult.executions Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.weth_behaves

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Body.RecordedResult.executions Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.usdc_behaves

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Body.RecordedResult.executions Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.usdc_sends_keep_usable

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Body.RecordedResult.executions Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_conduct_gives_kept_throughout

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Body.RecordedResult.executions Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_kept_gives_left_alone

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Body.RecordedResult.executions Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_position_kept_throughout

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Body.RecordedResult.executions Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_withdrawal_pays_headline

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Body.RecordedResult.executions Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_withdrawal_by_key_headline

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Body.RecordedResult.executions Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_conduct_gives_kept_inside

/-- info: -/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.usdc_books_as_read

# Blanc common API registry

Choose the question nearest your proof. Each link goes to the module that
owns the definitions or lemmas. For a short description of an unfamiliar
file, use the [module inventory](MODULE_INVENTORY.md). For the source of a
goal-sensitive suggestion, see the [recipe registry](PROOF_RECIPES.md).

**Method-entry template (rule from 2026-11-01).** Most entries name
declarations. An entry that instead prescribes a *method* (how to discharge a
class of goals: a tactic route, a kernel decision, a chunking or batching
scheme, a generator option) must carry four lines, so that a wrong method
cannot stand unmeasured the way the hand-chunked Keccak recipe that produced
37k lines did:

```
- Probe: <the smallest goal or module the method was tried on, by path>
- Measured cost: <elaboration seconds and lines on that probe; kernel or heap if relevant; host>
- Simplest alternative tried: <the plainer route, e.g. one `decide +kernel` or an existing lemma, and its measured cost or why it fails>
- Date: <YYYY-MM-DD of the measurement>
```

A new or changed method entry without these lines is unmeasured guidance and
should not be added; recipes in `scripts/proof-recipes.toml` follow the same
rule in their `preferred_path` or `boundary` text. Existing entries gain the
lines when next changed or relied on, not by a wholesale rewrite.

## Root: what are you trying to do?

- [Execution](#e--execution) covers instructions, calls and recorded places.
- [Invariance](#i--invariance-and-noninterference) covers the observations that survive a step or child frame.
- [State](#s--state-and-machine-updates) covers accounts, slots, nonces and words.
- [Memory](#m--bytes-and-memory) covers byte windows, pointers, decoding and hash inputs.
- [Settlement](#t--settlement) covers rollback, delegation and transfers.
- [Deployment](#c--compilation-and-deployment) covers lifted code, dispatch and gas.
- [Concentrated liquidity](#l--concentrated-liquidity) covers arithmetic, position updates and swaps.

### Which fork applies at a given block?

Use the mainnet schedule to select the fork and the history lemmas to transport that choice over an interval.

- [`Blanc/Chain/MainnetForks.lean`](../Blanc/Chain/MainnetForks.lean)
- [`Blanc/Chain/ForkHistory.lean`](../Blanc/Chain/ForkHistory.lean)
- [`Blanc/Chain/ForkHistoryAxioms.lean`](../Blanc/Chain/ForkHistoryAxioms.lean)

### Where can I get a goal-specific suggestion?

The shared tactic dispatches on the current goal. See [proof recipes](PROOF_RECIPES.md) for the registered examples.

- [`Blanc/Tactics.lean`](../Blanc/Tactics.lean)

## E — execution

### E1. Locate an instruction or an entered frame

Start with the frame and the spine of its run. An index on that spine follows one frame and skips the internals of its children.

- [`Blanc/Chain/FrameFacts.lean`](../Blanc/Chain/FrameFacts.lean)
- [`Blanc/Chain/FrameWindowFacts.lean`](../Blanc/Chain/FrameWindowFacts.lean)
- [`Blanc/Chain/NodeKindFacts.lean`](../Blanc/Chain/NodeKindFacts.lean)
- [`Blanc/Chain/RunFacts.lean`](../Blanc/Chain/RunFacts.lean)
- [`Blanc/Chain/SpineBridge.lean`](../Blanc/Chain/SpineBridge.lean)
- [`Blanc/Chain/SpineBridgeFacts.lean`](../Blanc/Chain/SpineBridgeFacts.lean)
- [`Blanc/Chain/SpineStep.lean`](../Blanc/Chain/SpineStep.lean)
- [`Blanc/Chain/SpineNodes.lean`](../Blanc/Chain/SpineNodes.lean)

### E2. Relate two points on one execution

For a prefix, use the order on the spine. For a history observation, locate the enclosing place and the visits that reach it.

- [`Blanc/Chain/SpineMembership.lean`](../Blanc/Chain/SpineMembership.lean) gives membership
  of the first visit with any enclosing path (`head_visit_mem`) and an event witness for
  each frame spine node (`spine_event_exists`).
- [`Blanc/Chain/SpinePrefixEdges.lean`](../Blanc/Chain/SpinePrefixEdges.lean)
- [`Blanc/Chain/SpineVisitBounds.lean`](../Blanc/Chain/SpineVisitBounds.lean)
- [`Blanc/Chain/SpineItems.lean`](../Blanc/Chain/SpineItems.lean) provides
  `SpineCarry.each` for observations of all steps and calls of a committed trace.
  A property of the frame descends into successful children and suffices at each call site.
- [`Blanc/Chain/AdjacentPairs.lean`](../Blanc/Chain/AdjacentPairs.lean)
- [`Blanc/Chain/PointPairs.lean`](../Blanc/Chain/PointPairs.lean)
- [`Blanc/Chain/VisitNodes.lean`](../Blanc/Chain/VisitNodes.lean) gives
  `PlaceCarry.VisitIn.rawNodes` to locate any node in a visited frame within the
  enclosing run. Use `PlaceCarry.VisitIn.everywhere_tried` to transport
  membership of attempted items, including calls whose effects roll back.
- [`Blanc/Chain/MemberPlaces.lean`](../Blanc/Chain/MemberPlaces.lean)

Exact axiom checks for this topic

- [`Blanc/Chain/SpineItemsAxioms.lean`](../Blanc/Chain/SpineItemsAxioms.lean)
- [`Blanc/Chain/VisitNodesAxioms.lean`](../Blanc/Chain/VisitNodesAxioms.lean)
- [`Blanc/Chain/MemberPlacesAxioms.lean`](../Blanc/Chain/MemberPlacesAxioms.lean)

### E3. Recover the calls a frame attempted

Use the tried view to inspect calls whose effects may later disappear. For a committed result see T2.

- [`Blanc/Chain/TriedCallFrames.lean`](../Blanc/Chain/TriedCallFrames.lean)
- For a call listed anywhere in a frame's attempted trace,
  [`Blanc/Chain/TriedCallSites.lean`](../Blanc/Chain/TriedCallSites.lean) provides
  `CallView.tried_call_item`. It recovers the spawning frame, site, caller,
  message and [`Blanc/Lift/CallKeepRun.lean`](../Blanc/Lift/CallKeepRun.lean) evidence for the
  actual child. The site inherits any property passed to every entered child.
  Use `CallView.tried_call_site` when just the sender and message suffice.
- [`Blanc/Chain/NestedCallRecord.lean`](../Blanc/Chain/NestedCallRecord.lean) gives
  `CallView.RanAt.recorded` for lifting the site node, child and result
  of an inner call into the enclosing frame. Apply `CallView.visit_call_record`
  for an arbitrary visit in the enclosing execution, including one whose
  effects roll back.
- [`Blanc/Chain/SpineCallRecord.lean`](../Blanc/Chain/SpineCallRecord.lean) gives
  `spine_call_record` to recover the exact site, child and result in
  `Frame.Run.calls` from a spine member and its `nodeSpawn`.
- [`Blanc/Chain/EverywhereByMem.lean`](../Blanc/Chain/EverywhereByMem.lean)
- [`Blanc/Lift/CallViewTried.lean`](../Blanc/Lift/CallViewTried.lean)

Exact axiom checks for this topic

- [`Blanc/Chain/TriedCallFramesAxioms.lean`](../Blanc/Chain/TriedCallFramesAxioms.lean)
- [`Blanc/Chain/TriedCallSitesAxioms.lean`](../Blanc/Chain/TriedCallSitesAxioms.lean)
- [`Blanc/Chain/NestedCallRecordAxioms.lean`](../Blanc/Chain/NestedCallRecordAxioms.lean)
- [`Blanc/Chain/EverywhereByMemAxioms.lean`](../Blanc/Chain/EverywhereByMemAxioms.lean)

### E4. Identify a caller, the recipient and the code run

In particular `tried_call_start_code` exposes the code at the start of a tried call.

- [`Blanc/Chain/Recipients.lean`](../Blanc/Chain/Recipients.lean)
- [`Blanc/Chain/RecipientsFacts.lean`](../Blanc/Chain/RecipientsFacts.lean)
- [`Blanc/Chain/SpawnCaller.lean`](../Blanc/Chain/SpawnCaller.lean)
- For a successful recorded call before a later node on the caller's spine,
  `call_ranAt` recovers the actual child, call site, and kept settlement
  when successful entry-only returns are excluded. `RanAt.next_onSpine`
  locates the caller's resumed node immediately after that call.
  `visit_mem_spine_of_noSpawn` puts every visit of a childless frame on the
  frame's own spine. These facts are in
  [`Blanc/Chain/SpawnFinished.lean`](../Blanc/Chain/SpawnFinished.lean).
- [`Blanc/Chain/CallEntryWarm.lean`](../Blanc/Chain/CallEntryWarm.lean)
- [`Blanc/Chain/RootCallerCode.lean`](../Blanc/Chain/RootCallerCode.lean)
- [`Blanc/Chain/RootSender.lean`](../Blanc/Chain/RootSender.lean)
- [`Blanc/Chain/RootTarget.lean`](../Blanc/Chain/RootTarget.lean)
- [`Blanc/Uniswap/V4/Proof/IntegrityCodeHeldCalls.lean`](../Blanc/Uniswap/V4/Proof/IntegrityCodeHeldCalls.lean)

Exact axiom checks for this topic

- [`Blanc/Chain/SpawnFinishedAxioms.lean`](../Blanc/Chain/SpawnFinishedAxioms.lean)
- [`Blanc/Chain/CallEntryWarmAxioms.lean`](../Blanc/Chain/CallEntryWarmAxioms.lean)
- [`Blanc/Chain/RootTargetAxioms.lean`](../Blanc/Chain/RootTargetAxioms.lean)

### E5. Pass from instruction indices to execution segments

Locate the start, return and visits with the bridge lemmas before projecting a segment into the history.

- [`Blanc/Chain/SegmentBridge.lean`](../Blanc/Chain/SegmentBridge.lean)
- [`Blanc/Chain/SegmentBridgeCover.lean`](../Blanc/Chain/SegmentBridgeCover.lean)
- [`Blanc/Chain/SegmentBridgeEnd.lean`](../Blanc/Chain/SegmentBridgeEnd.lean)
- [`Blanc/Chain/SegmentBridgeRoot.lean`](../Blanc/Chain/SegmentBridgeRoot.lean)
- [`Blanc/Chain/SegmentBridgeReturn.lean`](../Blanc/Chain/SegmentBridgeReturn.lean)
- [`Blanc/Chain/SegmentBridgeVisits.lean`](../Blanc/Chain/SegmentBridgeVisits.lean) and
  [`Blanc/Chain/SegmentBridgeReturn.lean`](../Blanc/Chain/SegmentBridgeReturn.lean) recover the
  entered frame and spine index behind a history visit or return boundary.
  [`Blanc/Chain/SegmentBridgeEnd.lean`](../Blanc/Chain/SegmentBridgeEnd.lean) proves existence and
  uniqueness of the next segment end for a finishing run.
  [`Blanc/Chain/SegmentBridgeCover.lean`](../Blanc/Chain/SegmentBridgeCover.lean) locates the child's first
  visit, the caller's return, and the successor of a finishing visit in the enclosing history. `History.observed_kept`
  in [`Blanc/Chain/PointPairs.lean`](../Blanc/Chain/PointPairs.lean) applies to both kinds of observation.
- [`Blanc/Chain/SegmentPlaces.lean`](../Blanc/Chain/SegmentPlaces.lean)

### E6. Discharge a possible execution fault

The spawn and precompile cases have separate entry conditions. The result of signature recovery has its own module.

- Start with `spawnedChildReturns` for a spawned child. Use `run_ne_error` for the run-level
  argument.
  [`Blanc/Chain/NoFault.lean`](../Blanc/Chain/NoFault.lean),
  [`Blanc/Chain/NoFaultRun.lean`](../Blanc/Chain/NoFaultRun.lean).
- [`Blanc/Chain/NoFaultPrecompile.lean`](../Blanc/Chain/NoFaultPrecompile.lean)
- [`Blanc/Chain/NoFaultRun.lean`](../Blanc/Chain/NoFaultRun.lean)
- [`Blanc/Chain/NoFaultSpawn.lean`](../Blanc/Chain/NoFaultSpawn.lean)
- [`Blanc/Chain/EcrecoverResult.lean`](../Blanc/Chain/EcrecoverResult.lean)

Exact axiom checks for this topic

- [`Blanc/Chain/NoFaultAxioms.lean`](../Blanc/Chain/NoFaultAxioms.lean)

### E7. Identify retained and in-progress calls

A call site remains observable on entry. The recorded outcome determines what survives in the history.

- [`Blanc/Chain/HistoryFrames.lean`](../Blanc/Chain/HistoryFrames.lean)
- Use `outcome`, `ReturnsWithin` and `activity` to say what one call returns, with how much gas, and
  what is done in it, and `callData` and `abiBytes` for its input.
  [`Blanc/Chain/CallOutcome.lean`](../Blanc/Chain/CallOutcome.lean)
- [`Blanc/Chain/DidCallSites.lean`](../Blanc/Chain/DidCallSites.lean)
- [`Blanc/Chain/DoneCallFacts.lean`](../Blanc/Chain/DoneCallFacts.lean)
- Use `ReachedOutside` for a prefix that stays outside an account and `SpineCarry.frame` for a
  predicate propagated through retained children.
  [`Blanc/Chain/FrameInProgress.lean`](../Blanc/Chain/FrameInProgress.lean),
  [`Blanc/Chain/SpineCarry.lean`](../Blanc/Chain/SpineCarry.lean).
- [`Blanc/Chain/HistoryInProgress.lean`](../Blanc/Chain/HistoryInProgress.lean)
- [`Blanc/Chain/SiteFacts.lean`](../Blanc/Chain/SiteFacts.lean)
- [`Blanc/Chain/CallsWithin.lean`](../Blanc/Chain/CallsWithin.lean)

Exact axiom checks for this topic

- [`Blanc/Chain/CallsWithinAxioms.lean`](../Blanc/Chain/CallsWithinAxioms.lean)

### E8. Find the block or interval containing a place

The history supplies block context and frame size. Place lemmas give the order and membership facts needed for a subinterval.

- [`Blanc/Chain/History.lean`](../Blanc/Chain/History.lean)
- [`Blanc/Chain/HistoryBlockContext.lean`](../Blanc/Chain/HistoryBlockContext.lean)
- [`Blanc/Chain/HistoryFrameSizes.lean`](../Blanc/Chain/HistoryFrameSizes.lean)
- [`Blanc/Chain/HistoryFromBlock.lean`](../Blanc/Chain/HistoryFromBlock.lean)
- [`Blanc/Chain/PlaceHistory.lean`](../Blanc/Chain/PlaceHistory.lean)
- [`Blanc/Chain/PlaceJoint.lean`](../Blanc/Chain/PlaceJoint.lean)
- [`Blanc/Chain/PlaceRange.lean`](../Blanc/Chain/PlaceRange.lean)
- Track storage at visits. When a frame may self-destruct, use `PlaceRulesD` and `visits_placeD`
  under the indicated fork assumptions.
  [`Blanc/Chain/PlaceVisits.lean`](../Blanc/Chain/PlaceVisits.lean),
  [`Blanc/Chain/PlaceDestruct.lean`](../Blanc/Chain/PlaceDestruct.lean),
  [`Blanc/Chain/PlaceVisitsD.lean`](../Blanc/Chain/PlaceVisitsD.lean).
- [`Blanc/Chain/PlaceVisitsD.lean`](../Blanc/Chain/PlaceVisitsD.lean)

Exact axiom checks for this topic

- [`Blanc/Chain/HistoryBlockContextAxioms.lean`](../Blanc/Chain/HistoryBlockContextAxioms.lean)
- [`Blanc/Chain/HistoryFromBlockAxioms.lean`](../Blanc/Chain/HistoryFromBlockAxioms.lean)
- [`Blanc/Chain/PlaceHistoryAxioms.lean`](../Blanc/Chain/PlaceHistoryAxioms.lean)
- [`Blanc/Chain/PlaceJointAxioms.lean`](../Blanc/Chain/PlaceJointAxioms.lean)
- [`Blanc/Chain/PlaceRangeAxioms.lean`](../Blanc/Chain/PlaceRangeAxioms.lean)
- [`Blanc/Chain/PlaceVisitsAxioms.lean`](../Blanc/Chain/PlaceVisitsAxioms.lean)
- [`Blanc/Chain/PlaceVisitsDAxioms.lean`](../Blanc/Chain/PlaceVisitsDAxioms.lean)

## I — invariance and noninterference

### I1. Carry a predicate over consecutive instructions

Use the step relation for one edge, then a spine invariant for a complete frame.

- [`Blanc/Chain/StepRecords.lean`](../Blanc/Chain/StepRecords.lean) says what one step does to a
  frame's pending deletions, created accounts and logs. `step_records` gives `SameRecords` for every
  step but a `LOG` and a `SELFDESTRUCT` that schedules its own account, and shows that neither
  happens in a static frame. `step_spawn_records` is the case of a spawned child's checkpoint.
- [`Blanc/Chain/SpineInvariant.lean`](../Blanc/Chain/SpineInvariant.lean) supplies `spine_all_of_edges`
  for carrying a world predicate from entry to every node of a frame.
  [`Blanc/Lift/SpineTransient.lean`](../Blanc/Lift/SpineTransient.lean) gives `quiet_parentNext_transient`
  for a continuation that neither spawns a child nor executes `TSTORE`.
- [`Blanc/Chain/SpineCarry.lean`](../Blanc/Chain/SpineCarry.lean)
- [`Blanc/Chain/PlaceCarry.lean`](../Blanc/Chain/PlaceCarry.lean) relates storage across
  halts and successful returns (`HaltAt.storage_kept`, `RanAt.returned_kept`) and gives
  the changed word and untouched words at a successful store (`sstore_post_world`).
- [`Blanc/Chain/PlaceDestruct.lean`](../Blanc/Chain/PlaceDestruct.lean)
- [`Blanc/Chain/CallFreeKeeps.lean`](../Blanc/Chain/CallFreeKeeps.lean)

Exact axiom checks for this topic

- [`Blanc/Chain/SpineCarryAxioms.lean`](../Blanc/Chain/SpineCarryAxioms.lean)
- [`Blanc/Chain/PlaceCarryAxioms.lean`](../Blanc/Chain/PlaceCarryAxioms.lean)
- [`Blanc/Chain/PlaceDestructAxioms.lean`](../Blanc/Chain/PlaceDestructAxioms.lean)

### I2. Show that a static or quiet computation preserves storage

The static subtree covers children. For an ordinary frame, `storage_of_local_frame` addresses one key omitted by its stores.

- [`Blanc/Chain/StaticCallFacts.lean`](../Blanc/Chain/StaticCallFacts.lean)
- [`Blanc/Chain/StaticCallLogs.lean`](../Blanc/Chain/StaticCallLogs.lean) proves that a static frame
  emits no log (`static_run_logs`) and that a caller resumes from a static call with the logs it had
  (`static_call_logs`), without state gas and with no premise on the code called.
- [`Blanc/Chain/StaticSubtree.lean`](../Blanc/Chain/StaticSubtree.lean)
- [`Blanc/Chain/SystemCallsQuiet.lean`](../Blanc/Chain/SystemCallsQuiet.lean)
- [`Blanc/Lift/LocalFrameStorage.lean`](../Blanc/Lift/LocalFrameStorage.lean) proves
  `storage_of_local_frame` for any key omitted by the frame's stores when
  `localStorageOp` holds along the spine. It excludes messages and self-destruction.
  Use `storage_of_local_next` for one edge and `invariant_of_local_frame` to
  carry a predicate determined by the persistent state through a finishing halt.
  `invariant_of_frame_edges` permits messages when the edge proof handles them.
- [`Blanc/Lift/LocalWord.lean`](../Blanc/Lift/LocalWord.lean) proves `local_word` for a predicate
  carried by writes to a single slot, and `local_word_after_store` when
  the first store establishes that predicate.
- [`Blanc/Lift/QuietCallStorage.lean`](../Blanc/Lift/QuietCallStorage.lean)
- [`Blanc/Lift/QuietFrameStorage.lean`](../Blanc/Lift/QuietFrameStorage.lean)
- [`Blanc/Lift/StorageQuiet.lean`](../Blanc/Lift/StorageQuiet.lean) checks a certified prefix for the absence of messages, persistent stores and self-destruction. Use `StorageQuiet.noStore` for any exit and `StorageQuiet.words` for preservation at a successful return.

### I3. Track writes and reads in a static frame

Distinguish storage and transient state. `ReadOnlySpine` characterizes a quiet stretch and `permission_spine_transient` carries the transient store.

- [`Blanc/Lift/StaticCallRoute.lean`](../Blanc/Lift/StaticCallRoute.lean) proves
  `staticcall_direct` and `staticcall_precompile_of_direct` for a target whose
  code is no delegation designator, whether or not the fork has delegation.
  `staticcall_precompile` is the form for forks before Prague. State gas is off.
- [`Blanc/Lift/PrecompileCall.lean`](../Blanc/Lift/PrecompileCall.lean) says what a
  static call to a precompile did at a spine node: start with
  `precompileNode_effects`, or `sha256Node_effects`, `modexpNode_effects` and
  `pointEvaluationNode_effects`. Its axiom checks are in
  [`Blanc/Lift/PrecompileCallAxioms.lean`](../Blanc/Lift/PrecompileCallAxioms.lean).
- What each precompile returns and charges:
  [`Blanc/Chain/Sha256Result.lean`](../Blanc/Chain/Sha256Result.lean);
  [`Blanc/Chain/ModexpResult.lean`](../Blanc/Chain/ModexpResult.lean) on three
  words; [`Blanc/Chain/PointEvaluationResult.lean`](../Blanc/Chain/PointEvaluationResult.lean),
  whose `PointEvaluationAccepted` names the accepted inputs.
  [`Blanc/Chain/EcrecoverResult.lean`](../Blanc/Chain/EcrecoverResult.lean)
  classifies successful ECRECOVER output at dispatch and after settlement
  as empty bytes or a zero-padded address.
  [`Blanc/Chain/PrecompileEntry.lean`](../Blanc/Chain/PrecompileEntry.lean) settles
  any precompile's result at entry, and
  [`Blanc/Chain/WordBytes.lean`](../Blanc/Chain/WordBytes.lean) reads and writes
  numbers in 32-byte windows.
- [`Blanc/Lift/StaticCallStorage.lean`](../Blanc/Lift/StaticCallStorage.lean)
- [`Blanc/Lift/StaticReadCert.lean`](../Blanc/Lift/StaticReadCert.lean) reads the operations of a
  frame off its certificate. `lift_spine_admitted` takes any opcode test decided by `entriesOpsOk`
  and covers every exit of the frame. With `staticReadOp` and `StaticRead.of_op` it gives the
  premise of `reads_of_static_frame`.
- [`Blanc/Lift/StaticReadDelegate.lean`](../Blanc/Lift/StaticReadDelegate.lean) lifts a
  `StaticReadCode` proof to the caller with `reads_of_delegate_next`.
  Supply the current target code, the operand and a proof that the
  target has no delegation designator. `delegatecall_spawn_fields` in
  [CodeHistoryRoute](../Blanc/Chain/CodeHistoryRoute.lean) gives the
  child's call kind, absence of value transfer and unchanged block.
- [`Blanc/Lift/StaticReadFrame.lean`](../Blanc/Lift/StaticReadFrame.lean) gives
  `reads_of_static_frame` for a finishing frame without stores or
  self-destruction whose only messages are static calls. `ReadsKept`
  records all storage words and every existing nonempty code.
- [`Blanc/Lift/StaticReadBytes.lean`](../Blanc/Lift/StaticReadBytes.lean) proves `StaticRead` of a
  frame from a linear check of its bytes, for code without a certificate.
- [`Blanc/Lift/StaticReadTree.lean`](../Blanc/Lift/StaticReadTree.lean) carries storage and code from
  a frame that only reads to every call made below it: build a `ReadTree` for the first frame and
  use `ReadTree.tried_call` on a member of `everywhere (tried _)`.
- [`Blanc/Lift/ReadOnlyHistory.lean`](../Blanc/Lift/ReadOnlyHistory.lean) carries code and storage
  through a history for a set of accounts whose codes only read. Prove `OnlyRead` from the
  certificates and use `history_only_read` at the end of a later block or at a call made in one.
- [`Blanc/Lift/StaticStepStorage.lean`](../Blanc/Lift/StaticStepStorage.lean) proves that a coded account keeps its storage through static calls and stores by other recipients. Use `parentNext_static_storage` for a step, `storage_of_static_stretch_of_spared` for a spine segment, and `storage_of_static_stretch` when the segment contains no stores.
- [`Blanc/Lift/StaticStepTransient.lean`](../Blanc/Lift/StaticStepTransient.lean)
- [`Blanc/Uniswap/V4/Proof/SegmentQuietAccountingSpine.lean`](../Blanc/Uniswap/V4/Proof/SegmentQuietAccountingSpine.lean)
- [`Blanc/Uniswap/V4/Proof/SegmentClaimPermissionTransient.lean`](../Blanc/Uniswap/V4/Proof/SegmentClaimPermissionTransient.lean)

### I4. Carry storage from a call into the enclosing block

Use the quiet and body cases to bridge places where a frame proof ends and the caller or block resumes.

- Carry a predicate on storage through settlement. Use `op_account_settled_eq` to compare an
  operation’s final account with its interpreter result.
  [`Blanc/Chain/StorageCarry.lean`](../Blanc/Chain/StorageCarry.lean),
  [`Blanc/Chain/SettleKept.lean`](../Blanc/Chain/SettleKept.lean).
- [`Blanc/Chain/StorageCarryQuiet.lean`](../Blanc/Chain/StorageCarryQuiet.lean) gives
  `quiet_frame_carry` for a storage property determined by word reads.
  In blocks without state gas, a frame without successful persistent
  writes or selfdestruction on its own spine can delegate the proof to
  its child calls. Use `ownFramesCarry_of_quiet` to discharge nested
  frames and `history_storage_carry_of_quiet_members` for a history.
  For frames that also write unrelated words, use `RespectsKeys` to
  identify the words a property reads and `SparesKeys` to exclude writes
  to those words on the frame's own spine. Apply `frame_carry_on` for
  a single frame or `ownFramesCarry_on` for the nested calls.
  For a condition on the old and new values of a written word, use
  `RespectsWrites` and `WritesOnly`. Apply `frame_carry_writes` to the
  local writes or `ownFramesCarry_writes` to include nested calls.
  `RespectsKeys.writes` gives the special case of unchanged watched keys.
- [`Blanc/Chain/BodyStorageCarry.lean`](../Blanc/Chain/BodyStorageCarry.lean)
- [`Blanc/Chain/ReturnStorage.lean`](../Blanc/Chain/ReturnStorage.lean)
- [`Blanc/Chain/TransientKept.lean`](../Blanc/Chain/TransientKept.lean)
- [`Blanc/Chain/TransientKeptCode.lean`](../Blanc/Chain/TransientKeptCode.lean)
- [`Blanc/Chain/TransientRestored.lean`](../Blanc/Chain/TransientRestored.lean)
- [`Blanc/Chain/MessageTransient.lean`](../Blanc/Chain/MessageTransient.lean)

Exact axiom checks for this topic

- [`Blanc/Chain/StorageCarryAxioms.lean`](../Blanc/Chain/StorageCarryAxioms.lean)
- [`Blanc/Chain/StorageCarryQuietAxioms.lean`](../Blanc/Chain/StorageCarryQuietAxioms.lean)
- [`Blanc/Chain/BodyStorageCarryAxioms.lean`](../Blanc/Chain/BodyStorageCarryAxioms.lean)

### I5. Prove that code remains installed

Identify the affected address and check the creation, deletion and settlement cases. For the full code history see I6 and I7.

- [`Blanc/Chain/CodeKeeps.lean`](../Blanc/Chain/CodeKeeps.lean)
- [`Blanc/Chain/CodePersists.lean`](../Blanc/Chain/CodePersists.lean)
- [`Blanc/Chain/CodeHistoryConstructor.lean`](../Blanc/Chain/CodeHistoryConstructor.lean)
- [`Blanc/Chain/CodeHistoryDeletion.lean`](../Blanc/Chain/CodeHistoryDeletion.lean)
- [`Blanc/Chain/CodeHistoryNoDeletion.lean`](../Blanc/Chain/CodeHistoryNoDeletion.lean)
- To carry a storage word once it reaches its only allowed store value, use
  `onVisit_word_rules` for the frame carry or `spine_suffix_word` for two
  ordered visits on the same spine. `root_deletion_word` uses the same
  premises plus a local `SELFDESTRUCT` condition to derive the word where
  the deleting root settles.
  [`Blanc/Chain/DeletionWord.lean`](../Blanc/Chain/DeletionWord.lean).
- [`Blanc/Chain/RootDeletion.lean`](../Blanc/Chain/RootDeletion.lean)

Exact axiom checks for this topic

- [`Blanc/Chain/CodePersistsAxioms.lean`](../Blanc/Chain/CodePersistsAxioms.lean)
- [`Blanc/Chain/DeletionWordAxioms.lean`](../Blanc/Chain/DeletionWordAxioms.lean)
- [`Blanc/Chain/RootDeletionAxioms.lean`](../Blanc/Chain/RootDeletionAxioms.lean)

### I6. Locate a change of code inside a transaction

Work inward from the top-level event through the root, the frame and its interior. The cut lemmas isolate the corresponding transition.

- [`Blanc/Chain/CodeHistoryTop.lean`](../Blanc/Chain/CodeHistoryTop.lean)
- [`Blanc/Chain/CodeHistoryTopCut.lean`](../Blanc/Chain/CodeHistoryTopCut.lean)
- [`Blanc/Chain/CodeHistoryTopSuffix.lean`](../Blanc/Chain/CodeHistoryTopSuffix.lean)
- [`Blanc/Chain/CodeHistoryRootCut.lean`](../Blanc/Chain/CodeHistoryRootCut.lean)
- [`Blanc/Chain/CodeHistoryFrame.lean`](../Blanc/Chain/CodeHistoryFrame.lean)
- [`Blanc/Chain/CodeHistoryInterior.lean`](../Blanc/Chain/CodeHistoryInterior.lean)
- [`Blanc/Chain/CodeHistoryStateCut.lean`](../Blanc/Chain/CodeHistoryStateCut.lean)
- [`Blanc/Chain/CodeHistorySettlementCut.lean`](../Blanc/Chain/CodeHistorySettlementCut.lean)

### I7. Trace code changes over a history

Read the event order and the schedule alongside the visits. Operation inputs and their effects describe the individual changes.

- [`Blanc/Chain/CodeHistoryBody.lean`](../Blanc/Chain/CodeHistoryBody.lean)
- [`Blanc/Chain/CodeHistoryEffects.lean`](../Blanc/Chain/CodeHistoryEffects.lean)
- [`Blanc/Chain/CodeHistoryEventOrder.lean`](../Blanc/Chain/CodeHistoryEventOrder.lean)
- [`Blanc/Chain/CodeHistoryOperationCut.lean`](../Blanc/Chain/CodeHistoryOperationCut.lean)
- [`Blanc/Chain/CodeHistoryOperationInput.lean`](../Blanc/Chain/CodeHistoryOperationInput.lean)
- [`Blanc/Chain/CodeHistoryPlaces.lean`](../Blanc/Chain/CodeHistoryPlaces.lean)
- [`Blanc/Chain/CodeHistoryRoute.lean`](../Blanc/Chain/CodeHistoryRoute.lean)
- [`Blanc/Chain/CodeHistorySchedule.lean`](../Blanc/Chain/CodeHistorySchedule.lean)
- [`Blanc/Chain/CodeHistoryVisits.lean`](../Blanc/Chain/CodeHistoryVisits.lean)

### I8. Rule out calls from a codeless address

The caller, entry and run conditions describe one frame. The body, transaction and history results extend the argument over a span.

- [`Blanc/Chain/CodelessCaller.lean`](../Blanc/Chain/CodelessCaller.lean)
- [`Blanc/Chain/CodelessCount.lean`](../Blanc/Chain/CodelessCount.lean)
- [`Blanc/Chain/CodelessEntry.lean`](../Blanc/Chain/CodelessEntry.lean)
- [`Blanc/Chain/CodelessRun.lean`](../Blanc/Chain/CodelessRun.lean)
- [`Blanc/Chain/CodelessTransaction.lean`](../Blanc/Chain/CodelessTransaction.lean)
- Count sends over body operations and block ranges. Use `sentCount_unique` to isolate a single
  send.
  [`Blanc/Chain/CodelessBody.lean`](../Blanc/Chain/CodelessBody.lean),
  [`Blanc/Chain/CodelessSpan.lean`](../Blanc/Chain/CodelessSpan.lean),
  [`Blanc/Chain/CodelessCount.lean`](../Blanc/Chain/CodelessCount.lean).
- [`Blanc/Chain/CodelessHistory.lean`](../Blanc/Chain/CodelessHistory.lean)
- [`Blanc/Chain/CodelessSpan.lean`](../Blanc/Chain/CodelessSpan.lean)

Exact axiom checks for this topic

- [`Blanc/Chain/CodelessCallerAxioms.lean`](../Blanc/Chain/CodelessCallerAxioms.lean)
- [`Blanc/Chain/CodelessCountAxioms.lean`](../Blanc/Chain/CodelessCountAxioms.lean)
- [`Blanc/Chain/CodelessEntryAxioms.lean`](../Blanc/Chain/CodelessEntryAxioms.lean)
- [`Blanc/Chain/CodelessTransactionAxioms.lean`](../Blanc/Chain/CodelessTransactionAxioms.lean)
- [`Blanc/Chain/CodelessBodyAxioms.lean`](../Blanc/Chain/CodelessBodyAxioms.lean)
- [`Blanc/Chain/CodelessHistoryAxioms.lean`](../Blanc/Chain/CodelessHistoryAxioms.lean)
- [`Blanc/Chain/CodelessSpanAxioms.lean`](../Blanc/Chain/CodelessSpanAxioms.lean)

### I9. Carry a plain account or its balance

Use the account's state and the history assumptions together when a transaction spans a change in balance.

- [`Blanc/Chain/PlainBalance.lean`](../Blanc/Chain/PlainBalance.lean)
- [`Blanc/Chain/PlainHistory.lean`](../Blanc/Chain/PlainHistory.lean)
- [`Blanc/Chain/PlainKept.lean`](../Blanc/Chain/PlainKept.lean)
- [`Blanc/Chain/PlainPersists.lean`](../Blanc/Chain/PlainPersists.lean)

Exact axiom checks for this topic

- [`Blanc/Chain/PlainHistoryAxioms.lean`](../Blanc/Chain/PlainHistoryAxioms.lean)
- [`Blanc/Chain/PlainPersistsAxioms.lean`](../Blanc/Chain/PlainPersistsAxioms.lean)

## S — state and machine updates

### S1. Read an account, a mapping or a storage slot

Start with the account and address representation. Slot offsets and mapping words give the keys used by the storage reader.

- [`Blanc/Chain/Account.lean`](../Blanc/Chain/Account.lean)
- [`Blanc/Chain/AddrWords.lean`](../Blanc/Chain/AddrWords.lean)
- [`Blanc/Chain/MappingWords.lean`](../Blanc/Chain/MappingWords.lean) gives the digest of a mapping entry at offset zero (`hashSlot_zero`) and the 64-byte length of an address mapping preimage (`mapPre_length`).
- [`Blanc/Chain/SlotOffset.lean`](../Blanc/Chain/SlotOffset.lean)
- [`Blanc/Chain/Slots.lean`](../Blanc/Chain/Slots.lean)
- Read a persistent storage word directly from a state with `storageWord`.
  [`Blanc/Chain/StorageWord.lean`](../Blanc/Chain/StorageWord.lean).

### S2. Track the nonce before and after a transaction

Distinguish preparation, execution and settlement. Range facts cover an interval with a specified starting nonce.

- For a nonzero nonce and empty code at a reading, use
  [`Blanc/Chain/NoncePrepare.lean`](../Blanc/Chain/NoncePrepare.lean) to account for each
  authorization and [`Blanc/Chain/NonceTransaction.lean`](../Blanc/Chain/NonceTransaction.lean)
  for the prepared call, transaction and system operations. Either the
  nonce advances or the account stays plain.
  [`Blanc/Chain/NonceBody.lean`](../Blanc/Chain/NonceBody.lean) carries the alternative through
  recorded operations. [`Blanc/Chain/NonceRange.lean`](../Blanc/Chain/NonceRange.lean)
  gives `history_nonceAdvancesOrPlain` across a range of blocks.
- To track a positive nonce through a call tree, use
  [`Blanc/Chain/NonceRun.lean`](../Blanc/Chain/NonceRun.lean) for `NonceAtLeast` at frame
  exits and attempted calls, including reverted paths. Use
  [`Blanc/Chain/NonceSettlement.lean`](../Blanc/Chain/NonceSettlement.lean) across top-level
  and transaction settlement. [`Blanc/Chain/NonceCodeless.lean`](../Blanc/Chain/NonceCodeless.lean)
  rules out creation at the account and excludes a plain non-sender
  from the callers of all entered frames.
- [`Blanc/Chain/NonceSettlement.lean`](../Blanc/Chain/NonceSettlement.lean)
- [`Blanc/Chain/NonceTransaction.lean`](../Blanc/Chain/NonceTransaction.lean)
- [`Blanc/Chain/NonceBody.lean`](../Blanc/Chain/NonceBody.lean)
- [`Blanc/Chain/NonceCodeless.lean`](../Blanc/Chain/NonceCodeless.lean)
- [`Blanc/Chain/NonceRange.lean`](../Blanc/Chain/NonceRange.lean)

Exact axiom checks for this topic

- [`Blanc/Chain/NoncePrepareAxioms.lean`](../Blanc/Chain/NoncePrepareAxioms.lean)
- [`Blanc/Chain/NonceRunAxioms.lean`](../Blanc/Chain/NonceRunAxioms.lean)
- [`Blanc/Chain/NonceSettlementAxioms.lean`](../Blanc/Chain/NonceSettlementAxioms.lean)
- [`Blanc/Chain/NonceTransactionAxioms.lean`](../Blanc/Chain/NonceTransactionAxioms.lean)
- [`Blanc/Chain/NonceBodyAxioms.lean`](../Blanc/Chain/NonceBodyAxioms.lean)
- [`Blanc/Chain/NonceCodelessAxioms.lean`](../Blanc/Chain/NonceCodelessAxioms.lean)
- [`Blanc/Chain/NonceRangeAxioms.lean`](../Blanc/Chain/NonceRangeAxioms.lean)

### S3. Relate a stored word to its signed or address interpretation

The packed address and mask facts handle projections. For distinct offsets use `word_ne_add` or `word_add_left_cancel`.

- To rewrite the low 160 bits of a word as an address cast, use
  `mask160_eq_toAddress_toU256` in [`Blanc/Lift/AddressMask.lean`](../Blanc/Lift/AddressMask.lean).
- [`Blanc/Lift/PackedAddress.lean`](../Blanc/Lift/PackedAddress.lean)
- [`Blanc/Lift/WordBits.lean`](../Blanc/Lift/WordBits.lean)
- [`Blanc/Lift/WordSigned.lean`](../Blanc/Lift/WordSigned.lean)
- To find the highest set bit from a count of leading zeros, use `U256.leadingZeros_eq`,
  `U256.leadingZeros_bounds` or, at a power of two, `U256.leadingZeros_of_eq_two_pow` in
  [`Blanc/LeadingZeros.lean`](../Blanc/LeadingZeros.lean).
- [`Blanc/Lift/FullMathWord.lean`](../Blanc/Lift/FullMathWord.lean)
- [`Blanc/Uniswap/V4/Proof/WordsDistinct.lean`](../Blanc/Uniswap/V4/Proof/WordsDistinct.lean)

## M — bytes and memory

### M1. Join decoded bytes or look up a byte of code

Use `toBytes_join` for separately decoded hex lines and `LTrie.ofList` for a balanced lookup tree.

- [`Blanc/Uniswap/V4/HexJoin.lean`](../Blanc/Uniswap/V4/HexJoin.lean)
- [`Blanc/CodeTrie.lean`](../Blanc/CodeTrie.lean)
- [`Blanc/Lift/BytesWindow.lean`](../Blanc/Lift/BytesWindow.lean)

### M2. Read a window across a memory write

Use `Memory.read_append` for adjacent reads and `Memory.read_positionKey_58` for a read spanning writes. For a single word see `Memory.wordAt_write_self`.

- [`Blanc/Lift/MemFacts.lean`](../Blanc/Lift/MemFacts.lean)
- [`Blanc/Lift/MemoryWindows.lean`](../Blanc/Lift/MemoryWindows.lean)
- After an `MCOPY`, also when its ranges overlap: `Memory.byteAt_copyWithin` for a byte and
  `Memory.read_copyWithin_inside`, `_disjoint`, `_start`, `_end` and `_cover` for a window inside,
  away from, across or around the destination, in
  [`Blanc/Lift/MemoryCopy.lean`](../Blanc/Lift/MemoryCopy.lean).
- [`Blanc/Lift/AllocatedMemory.lean`](../Blanc/Lift/AllocatedMemory.lean)
- For Solidity structs and pointer arrays use `Cells.In` and `Heap` in
  [`Blanc/Lift/HeapCells.lean`](../Blanc/Lift/HeapCells.lean). Use `Heap.grow` for an allocation,
  `Heap.store` for a single field, `Heap.write` for a change to one block in place and
  `Heap.step` for several changes at once.
  Read-only blocks can share memory, including the empty array at `0x60`.
- [`Blanc/Lift/SelectorMemory.lean`](../Blanc/Lift/SelectorMemory.lean) gives
  `calldataSelector_lt` for the four-byte bound and `calldataSelector_of_word`
  for recovering the selector from the dispatcher's shifted word.
  `selector_high_bytes` gives the high four bytes after packing a selector,
  and `Memory.selector_of_wordAt` applies to a call reading at least one word.

### M3. Track the free memory pointer

Start from the pointer and its bounds. The step, entered-call and return-data results explain what persists at each transition.

- [`Blanc/Lift/FreePtr.lean`](../Blanc/Lift/FreePtr.lean)
- [`Blanc/Lift/FreePtrFacts.lean`](../Blanc/Lift/FreePtrFacts.lean)
- [`Blanc/Lift/FreePtrChain.lean`](../Blanc/Lift/FreePtrChain.lean)
- [`Blanc/Lift/FreePtr/BndInterval.lean`](../Blanc/Lift/FreePtr/BndInterval.lean)
- For an entered frame, use `nodeOk_of_entered` and `observations` in
  [`Blanc/Lift/FreePtr/Entered.lean`](../Blanc/Lift/FreePtr/Entered.lean). A certificate may
  use a bound from an exact storage key only when `StorageOk` holds at each
  instruction on that frame's spine. The default list of bounds is empty.
  [`Blanc/Chain/SpineVisitBounds.lean`](../Blanc/Chain/SpineVisitBounds.lean) gives
  `spine_visit_exists` and `entered_spine_memoryPotential_lt`.
  [`Blanc/Lift/MemoryWindows.lean`](../Blanc/Lift/MemoryWindows.lean) gives the extent of
  a nonempty write and the memory effect of a static call.
- [`Blanc/Lift/FreePtr/Run.lean`](../Blanc/Lift/FreePtr/Run.lean)
- [`Blanc/Lift/FreePtr/StaticReturnData.lean`](../Blanc/Lift/FreePtr/StaticReturnData.lean)
- [`Blanc/Lift/FreePtr/Step.lean`](../Blanc/Lift/FreePtr/Step.lean)

### M4. State the finite hash-separation premise

Use the actual preimages read and written over the span of interest. The facts module projects the premise onto a smaller list.

- [`Blanc/Chain/HashPremise.lean`](../Blanc/Chain/HashPremise.lean)
- [`Blanc/Chain/HashPremiseFacts.lean`](../Blanc/Chain/HashPremiseFacts.lean)

### M5. Find a return word or decode an argument

Connect the ABI offset and size to the returned byte range and the stack operands used by the decoder.

- [`Blanc/Lift/DecoderOps.lean`](../Blanc/Lift/DecoderOps.lean)
- [`Blanc/Lift/ReturnDataStep.lean`](../Blanc/Lift/ReturnDataStep.lean)
- [`Blanc/Lift/ReturnDataWord.lean`](../Blanc/Lift/ReturnDataWord.lean) supplies
  `Memory.read_write_take` for reading a prefix of a write at its start and
  `Memory.wordAt_write_sliceD` for the first word of a return-data copy.
  The copy must stay inside the source and include at least 32 bytes.
- [`Blanc/Lift/SolcAbiCopy.lean`](../Blanc/Lift/SolcAbiCopy.lean)
- [`Blanc/Lift/WordInputs.lean`](../Blanc/Lift/WordInputs.lean)

Exact axiom checks for this topic

- [`Blanc/Lift/SolcAbiCopyAxioms.lean`](../Blanc/Lift/SolcAbiCopyAxioms.lean)

### M6. Follow a compiler-generated string operation

The word layout is shared by copying, decoding, clearing and storing the string.

- [`Blanc/Lift/SolcStringWords.lean`](../Blanc/Lift/SolcStringWords.lean)
- [`Blanc/Lift/SolcStringCopy.lean`](../Blanc/Lift/SolcStringCopy.lean)
- [`Blanc/Lift/SolcStringDecode.lean`](../Blanc/Lift/SolcStringDecode.lean) supplies
  `SolcStringDecode.oneStores` for a single string and `.twoStores` for a
  word array followed by a string. `boundedLength` recovers the 2^32
  length bound from the combined length and end check.
  `AtString` records the pointer and
  length bounds, the caller's continuation and the stack depth.
- [`Blanc/Lift/SolcStringClear.lean`](../Blanc/Lift/SolcStringClear.lean)
- [`Blanc/Lift/SolcStringStore.lean`](../Blanc/Lift/SolcStringStore.lean) defines the Solidity
  0.6 calldata assignment tree, its table entries and the four forms of
  `SolcStringStore.Write`. [`Blanc/Lift/SolcStringWalk.lean`](../Blanc/Lift/SolcStringWalk.lean)
  proves `SolcStringStore.stores` for every prefix, using
  [`Blanc/Lift/SolcStringCopy.lean`](../Blanc/Lift/SolcStringCopy.lean) for the rounded copy
  count and [`Blanc/Lift/SolcStringClear.lean`](../Blanc/Lift/SolcStringClear.lean) for the old
  endpoint. `storesWithHeader` additionally locates the actual long-string
  header store on the helper spine. [`Blanc/Lift/SolcStringWords.lean`](../Blanc/Lift/SolcStringWords.lean) gives
  `shortValue_low`, `longValue_eq` and `oldCount_eq`. The latter accounts for
  clearing the word at offset zero even when the old header was short.
- [`Blanc/Lift/SolcStringWalk.lean`](../Blanc/Lift/SolcStringWalk.lean)

## T — settlement

### T1. Relate the top-level call to settlement

Use the root and top-level facts for the transaction boundary. For a child, check what the parent actually receives.

- [`Blanc/Chain/CalldataFloor.lean`](../Blanc/Chain/CalldataFloor.lean) gives
  `validateTransaction_capped_iff` for Osaka through BPO2,
  `calldata_floor_bounds` for the gas charged per byte,
  `validateTransaction_error_of_over_cap` and `validateTransaction_error_of_two_mib`
  for rejection, and `validateTransaction_of_call_budget` for EIP-1559 calls with an empty access list.
- [`Blanc/Chain/Root.lean`](../Blanc/Chain/Root.lean)
- [`Blanc/Chain/TopLevelFacts.lean`](../Blanc/Chain/TopLevelFacts.lean)
- [`Blanc/Chain/SettleKept.lean`](../Blanc/Chain/SettleKept.lean)
- [`Blanc/Chain/Rollback.lean`](../Blanc/Chain/Rollback.lean)

Exact axiom checks for this topic

- [`Blanc/Chain/SettleKeptAxioms.lean`](../Blanc/Chain/SettleKeptAxioms.lean)

### T2. Tell which effects survive a return

Follow the scan's frame stack, markers and undo records. The active window separates a pending call from its settled effects.

- [`Blanc/Chain/ScanFrames.lean`](../Blanc/Chain/ScanFrames.lean)
- [`Blanc/Chain/ScanFramesFacts.lean`](../Blanc/Chain/ScanFramesFacts.lean)
- [`Blanc/Chain/ScanMarkers.lean`](../Blanc/Chain/ScanMarkers.lean)
- [`Blanc/Chain/ScanRollback.lean`](../Blanc/Chain/ScanRollback.lean)
- [`Blanc/Chain/ScanRootedSites.lean`](../Blanc/Chain/ScanRootedSites.lean)
- [`Blanc/Chain/ScanStatic.lean`](../Blanc/Chain/ScanStatic.lean)
- [`Blanc/Chain/ScanStep.lean`](../Blanc/Chain/ScanStep.lean)
- [`Blanc/Chain/ScanUndo.lean`](../Blanc/Chain/ScanUndo.lean)
- [`Blanc/Chain/ScanUndoPlaces.lean`](../Blanc/Chain/ScanUndoPlaces.lean)
- Use `ScanStaticKeepsStatement` for persistent storage during a static invocation. The proof is
  `scan_static_keeps` in `Blanc/Chain/ScanWindow.lean`. For transient storage use
  `transient_of_static_stretch`.
  [`Blanc/Chain/ScanStatic.lean`](../Blanc/Chain/ScanStatic.lean),
  [`Blanc/Lift/StaticStepTransient.lean`](../Blanc/Lift/StaticStepTransient.lean).

### T3. Recover words across calls and settlement

The message and settlement lemmas follow a storage observation. For a single interval start with the segment scan.

- [`Blanc/Chain/WordsHistoryMessage.lean`](../Blanc/Chain/WordsHistoryMessage.lean)
- [`Blanc/Chain/WordsHistoryScans.lean`](../Blanc/Chain/WordsHistoryScans.lean)
- [`Blanc/Chain/WordsHistorySettlement.lean`](../Blanc/Chain/WordsHistorySettlement.lean)
- [`Blanc/Chain/WordsHistoryTrace.lean`](../Blanc/Chain/WordsHistoryTrace.lean)
- [`Blanc/Chain/SegmentScan.lean`](../Blanc/Chain/SegmentScan.lean)
- [`Blanc/Chain/SegmentScanBalance.lean`](../Blanc/Chain/SegmentScanBalance.lean)
- [`Blanc/Chain/SegmentScanSites.lean`](../Blanc/Chain/SegmentScanSites.lean)

### T4. Resolve a delegate call

Connect the operand on the caller's stack to the routed child and follow the child's execution back to the caller.

- [`Blanc/Chain/DelegateOperand.lean`](../Blanc/Chain/DelegateOperand.lean)
- [`Blanc/Chain/DelegateRouted.lean`](../Blanc/Chain/DelegateRouted.lean) gives `frame_visit_member_code_routed` for every visit in one frame, including rolled-back visits. [`Blanc/Chain/DelegateClosed.lean`](../Blanc/Chain/DelegateClosed.lean) adds exclusion of self-destruction for code persistence across transactions.
- [`Blanc/Chain/DelegateRun.lean`](../Blanc/Chain/DelegateRun.lean) gives
  `CallView.delegateRun` for a successful direct DELEGATECALL to
  a regular account. It recovers the executed code and exact return data.
- [`Blanc/Chain/DelegateSpine.lean`](../Blanc/Chain/DelegateSpine.lean)
- [`Blanc/Chain/DelegateClosed.lean`](../Blanc/Chain/DelegateClosed.lean)
- [`Blanc/Lift/DelegateCallBoundary.lean`](../Blanc/Lift/DelegateCallBoundary.lean)
- [`Blanc/Lift/DelegateReply.lean`](../Blanc/Lift/DelegateReply.lean) describes a
  DELEGATECALL's success flag, child, calldata and output copy.
  `delegateInputs` recovers the inherited caller, input bytes, post-pop
  stack, memory expansion and return destination as soon as a child is
  spawned. Use `delegateReply` for the resumed caller's view.

Exact axiom checks for this topic

- [`Blanc/Chain/DelegateOperandAxioms.lean`](../Blanc/Chain/DelegateOperandAxioms.lean)
- [`Blanc/Chain/DelegateSpineAxioms.lean`](../Blanc/Chain/DelegateSpineAxioms.lean)
- [`Blanc/Chain/DelegateClosedAxioms.lean`](../Blanc/Chain/DelegateClosedAxioms.lean)

### T5. Track ether over one call

Separate the balance change on entry from value sent by nested calls and the amount restored on failure.

- [`Blanc/Chain/Ether.lean`](../Blanc/Chain/Ether.lean)
- [`Blanc/Chain/EtherEnterFacts.lean`](../Blanc/Chain/EtherEnterFacts.lean)
- [`Blanc/Chain/EtherMoves.lean`](../Blanc/Chain/EtherMoves.lean)
- [`Blanc/Chain/EtherHistoryEntry.lean`](../Blanc/Chain/EtherHistoryEntry.lean)
- [`Blanc/Chain/EtherHistoryCalls.lean`](../Blanc/Chain/EtherHistoryCalls.lean)
- [`Blanc/Chain/EtherHistoryBalance.lean`](../Blanc/Chain/EtherHistoryBalance.lean)

### T6. Read ether across a history

Use the history trace and scan lemmas to connect a terminal observation to the frames that preceded it.

- [`Blanc/Chain/EtherHistoryTrace.lean`](../Blanc/Chain/EtherHistoryTrace.lean)
- [`Blanc/Chain/EtherHistoryFrames.lean`](../Blanc/Chain/EtherHistoryFrames.lean)
- [`Blanc/Chain/EtherHistoryScans.lean`](../Blanc/Chain/EtherHistoryScans.lean)
- [`Blanc/Chain/EtherHistoryTerminal.lean`](../Blanc/Chain/EtherHistoryTerminal.lean)

### T7. Follow the unused allowance of a transfer

The token record specifies how a balance depends on storage. The call selector and scan place a transfer within an enclosing execution.

- [`Blanc/Chain/TokenPremise.lean`](../Blanc/Chain/TokenPremise.lean)
- [`Blanc/Chain/TransferSelector.lean`](../Blanc/Chain/TransferSelector.lean)
- [`Blanc/Chain/ScanAllow.lean`](../Blanc/Chain/ScanAllow.lean)
- [`Blanc/Chain/PremiseAlong.lean`](../Blanc/Chain/PremiseAlong.lean)

### T8. Construct a contract-agnostic EIP-1559 EOA signature from a secp256k1 key

Use the self-contained secp256k1 signing stack when a transaction-level liveness theorem only needs `Secp256k1.IsEoa owner` instead of a caller-supplied signature and `recoverSender` premise. `Signing.lean` exports `exists_eip1559_signature_of_key` and `exists_eip1559_signature` against Jaune's `secp256k1.recover` and `recoverSender`.

- [`Blanc/Chain/FieldInverse.lean`](../Blanc/Chain/FieldInverse.lean)
- [`Blanc/Chain/Secp256k1/Primes.lean`](../Blanc/Chain/Secp256k1/Primes.lean)
- [`Blanc/Chain/Secp256k1/PrimesAxioms.lean`](../Blanc/Chain/Secp256k1/PrimesAxioms.lean)
- [`Blanc/Chain/Secp256k1/Curve.lean`](../Blanc/Chain/Secp256k1/Curve.lean)
- [`Blanc/Chain/Secp256k1/CurveAxioms.lean`](../Blanc/Chain/Secp256k1/CurveAxioms.lean)
- [`Blanc/Chain/Secp256k1/FieldBridge.lean`](../Blanc/Chain/Secp256k1/FieldBridge.lean)
- [`Blanc/Chain/Secp256k1/FieldBridgeAxioms.lean`](../Blanc/Chain/Secp256k1/FieldBridgeAxioms.lean)
- [`Blanc/Chain/Secp256k1/Jacobian.lean`](../Blanc/Chain/Secp256k1/Jacobian.lean)
- [`Blanc/Chain/Secp256k1/JacobianAxioms.lean`](../Blanc/Chain/Secp256k1/JacobianAxioms.lean)
- [`Blanc/Chain/Secp256k1/JacobianAdd.lean`](../Blanc/Chain/Secp256k1/JacobianAdd.lean)
- [`Blanc/Chain/Secp256k1/JacobianAddAxioms.lean`](../Blanc/Chain/Secp256k1/JacobianAddAxioms.lean)
- [`Blanc/Chain/Secp256k1/JacobianAffine.lean`](../Blanc/Chain/Secp256k1/JacobianAffine.lean)
- [`Blanc/Chain/Secp256k1/JacobianAffineAxioms.lean`](../Blanc/Chain/Secp256k1/JacobianAffineAxioms.lean)
- [`Blanc/Chain/Secp256k1/JacobianGroup.lean`](../Blanc/Chain/Secp256k1/JacobianGroup.lean)
- [`Blanc/Chain/Secp256k1/JacobianGroupAxioms.lean`](../Blanc/Chain/Secp256k1/JacobianGroupAxioms.lean)
- [`Blanc/Chain/Secp256k1/JointMul.lean`](../Blanc/Chain/Secp256k1/JointMul.lean)
- [`Blanc/Chain/Secp256k1/JointMulAxioms.lean`](../Blanc/Chain/Secp256k1/JointMulAxioms.lean)
- [`Blanc/Chain/Secp256k1/TxSigning.lean`](../Blanc/Chain/Secp256k1/TxSigning.lean)
- [`Blanc/Chain/Secp256k1/TxSigningAxioms.lean`](../Blanc/Chain/Secp256k1/TxSigningAxioms.lean)
- [`Blanc/Chain/Secp256k1/Recover.lean`](../Blanc/Chain/Secp256k1/Recover.lean)
- [`Blanc/Chain/Secp256k1/RecoverAxioms.lean`](../Blanc/Chain/Secp256k1/RecoverAxioms.lean)
- [`Blanc/Chain/Secp256k1/Signing.lean`](../Blanc/Chain/Secp256k1/Signing.lean)
- [`Blanc/Chain/Secp256k1/SigningAxioms.lean`](../Blanc/Chain/Secp256k1/SigningAxioms.lean)

## C — compilation and deployment

### C8. I need to write a program in Blanc and run its compiled bytes

- [`Blanc/NativePilot/Compiler/Blocks.lean`](../Blanc/NativePilot/Compiler/Blocks.lean)
  provides `Block`, `Part`, and the minimal push `p`. Open
  `Blanc.NativePilot.Blocks` to write `grouped[...]` for a list and
  `ops[...]` for an instruction run. `b name parts` builds a block. For one
  straight run and a transfer, use `gotoBlock name words target`. Use `link`
  for a name map and an ordinary `ProgOpt`, `assemble` for the program
  alone, or `image` for its bytes. The first block is the entry.
  An `invoke` places a local return tag above the arguments. Use `back` with
  that tag on top. An `enter` or `tail` calls a routine through another of
  its blocks. The linker resolves all destinations and joins chains of
  unconditional transfers. It reduces in the kernel, so
  `decide +kernel` can compare a program's image with a byte literal.
  `hashPair` hashes two words. `hashKey` takes the first word alone,
  keeping the mapping root in the second memory word. Use `low128`,
  `low160` and `msb` for masks and bit scans. The scan uses Osaka
  `CLZ` and expects a nonzero word. `creationImage` and `creationAtSelf`
  build creation code.
- [`Blanc/NativePilot/Compiler/Syntax.lean`](../Blanc/NativePilot/Compiler/Syntax.lean) and
  [`Blanc/NativePilot/Compiler/Soundness.lean`](../Blanc/NativePilot/Compiler/Soundness.lean)
  define the smaller language `Func`, `Prog` and prove `Prog.compile_run_eq`.
  They also hold the byte-slice decoding lemmas (`getOp_of_slice_next` and
  its siblings) that both compilers use.
- [`Blanc/NativePilot/Compiler/OptSoundness.lean`](../Blanc/NativePilot/Compiler/OptSoundness.lean)
  defines `FuncOpt`, `ProgOpt`, the compiler `ProgOpt.compile`, and the
  relation `ProgOpt.RunExact` over linked routines. `ProgOpt.compile_run_eq`
  carries a run of the program to `Frame.run` on the compiled bytes. It goes
  in that direction only.
- [`Blanc/NativePilot/Compiler/StepKit.lean`](../Blanc/NativePilot/Compiler/StepKit.lean) (`run_*`, for `Func`) and
  [`Blanc/NativePilot/Compiler/StepTactic.lean`](../Blanc/NativePilot/Compiler/StepTactic.lean) (`opt_*`, for `FuncOpt`)
  give one forward lemma per instruction. `opt_norm` collapses nested
  `wordPost` terms.
- [`Blanc/NativePilot/Compiler/Optimize.lean`](../Blanc/NativePilot/Compiler/Optimize.lean)
  holds peephole rewrites, each with a lemma on `FuncOpt.RunExact`.

### C9. I need to verify deployed bytecode Blanc did not compile

The kernel checks the certificate against the runtime bytes. Soundness connects an actual execution to a lifted run. For dispatch, store paths, calls, returns and gas, see the branches below.

- [`Blanc/Lift/Basic.lean`](../Blanc/Lift/Basic.lean)
- [`Blanc/Lift/FuncEq.lean`](../Blanc/Lift/FuncEq.lean)
- [`Blanc/Lift/Transfer.lean`](../Blanc/Lift/Transfer.lean)

#### C9.1. I need the lifted language and a checked certificate

Start with `SFunc` for the program tree and `Cert.check` for its entries. CheckFast reads bytes through tries. See the [lift workflow](LIFT_WORKFLOW.md) for certificate construction.

- [`Blanc/Lift/Basic.lean`](../Blanc/Lift/Basic.lean)
- [`Blanc/Lift/Check.lean`](../Blanc/Lift/Check.lean)
- [`Blanc/Lift/CheckFast.lean`](../Blanc/Lift/CheckFast.lean)
- [`Blanc/Lift/Sound.lean`](../Blanc/Lift/Sound.lean)

#### C9.2. Connect code and its abstract interpretation

Look up instruction decoding and the start of each piece of code before using the abstract execution and soundness results.

- [`Blanc/Lift/Abs.lean`](../Blanc/Lift/Abs.lean)
- [`Blanc/Lift/AbsSound.lean`](../Blanc/Lift/AbsSound.lean)
- [`Blanc/Lift/CodeStarts.lean`](../Blanc/Lift/CodeStarts.lean)

#### C9.3. Check message stack laws

The checker and its soundness proof give the connection to execution. `messageStackLaw_all` and `ProgMessageLaw.of_all` cover message operations.

- [`Blanc/Lift/Check.lean`](../Blanc/Lift/Check.lean)
- [`Blanc/Lift/Transfer.lean`](../Blanc/Lift/Transfer.lean)

#### C9.4. Follow a call through dispatch

The selector, dispatch keys, suffix and effects narrow down the entry reached by the caller.

- [`Blanc/Lift/CalldataSelectorWord.lean`](../Blanc/Lift/CalldataSelectorWord.lean)
- [`Blanc/Lift/BinaryDispatch.lean`](../Blanc/Lift/BinaryDispatch.lean) checks binary Solidity selector trees, including nonpayable entry, short calldata, and cuts. `BinaryDispatch.Search.toHandler` carries the entry world, selector stack and initialized memory to the selected body. `Search.quiet` verifies the complementary selectors against a closed storage-preserving mask. `verify` checks both arms of every ordering test.
- [`Blanc/Lift/DispatchKeys.lean`](../Blanc/Lift/DispatchKeys.lean)
- [`Blanc/Lift/DispatchSuffix.lean`](../Blanc/Lift/DispatchSuffix.lean) resumes symbolic
  storage analysis with `BinaryDispatch.callSuffix` and `.suffixKeys`.
  The return count and frame size come from the checked internal entry.
  `callSuffixWith` passes the caller's own store predicate and the helper's
  location into the proof of the combined suffix.
  `BinaryDispatch.acceptedIn` transports hash evidence to the original frame.
- [`Blanc/Lift/DispatchEffects.lean`](../Blanc/Lift/DispatchEffects.lean)
  gives `BinaryDispatch.Search.effects` for a committed selector run.
  `return_of_noFinish` supplies a returning spine for each named helper
  whose certified tree has no successful frame exit.

#### C9.5. Connect calldata to stack operands

Use `StackMatches.empty` for an empty abstract prefix and `StackMatches.drop` when removing a prefix. The order and prior modules record earlier calls.

- [`Blanc/Lift/CalldataKeys.lean`](../Blanc/Lift/CalldataKeys.lean)
- [`Blanc/Lift/CallDataTrack.lean`](../Blanc/Lift/CallDataTrack.lean)
- [`Blanc/Lift/CallDataTrackStep.lean`](../Blanc/Lift/CallDataTrackStep.lean)
- [`Blanc/Lift/CallDataTrackRun.lean`](../Blanc/Lift/CallDataTrackRun.lean)
- [`Blanc/Lift/CallDataTrackReport.lean`](../Blanc/Lift/CallDataTrackReport.lean)
- For a checked status guard that establishes a successful call before a terminal instruction,
  use [`Blanc/Lift/CallDataTrackOrder.lean`](../Blanc/Lift/CallDataTrackOrder.lean)'s `order_sound`.
  The guard transfer and original-spine indices are in
  [`Blanc/Lift/CallDataTrackPrior.lean`](../Blanc/Lift/CallDataTrackPrior.lean). `Prior.recorded` recovers
  the same call's record, including its result. The terminal checked here is SELFDESTRUCT,
  including a prefix ending at that instruction. The caller supplies the semantics of the
  selected packet.
- [`Blanc/Lift/CallDataTrackPrior.lean`](../Blanc/Lift/CallDataTrackPrior.lean)

#### C9.6. Explain an executed prefix

For individual edges see StepFacts. Prefix, straight-line execution and jump proofs recover the path leading to an observation.

- [`Blanc/Lift/FrameBridge.lean`](../Blanc/Lift/FrameBridge.lean)
- [`Blanc/Lift/NextTrace.lean`](../Blanc/Lift/NextTrace.lean) recovers the
  continuing instruction runs on a certified straight-line predecessor path.
  `nextTrace_back` returns the actual intermediate states for a word or
  memory calculation along the selected path.
- [`Blanc/Lift/NodeKinds.lean`](../Blanc/Lift/NodeKinds.lean)
- [`Blanc/Lift/StepFacts.lean`](../Blanc/Lift/StepFacts.lean)
- [`Blanc/Lift/SpinePrefix.lean`](../Blanc/Lift/SpinePrefix.lean)
- [`Blanc/Lift/SpinePrefixRun.lean`](../Blanc/Lift/SpinePrefixRun.lean)
- [`Blanc/Lift/SpinePrefixStep.lean`](../Blanc/Lift/SpinePrefixStep.lean)
- [`Blanc/Lift/SpineStraight.lean`](../Blanc/Lift/SpineStraight.lean)
- [`Blanc/Lift/SpineStep.lean`](../Blanc/Lift/SpineStep.lean) carries the stack, memory, context, and world
  through individual instructions and branches. `SpineStep` accepts both store-segment proofs and
  `BeforeBoundary F m G`, which proves any goal `G` while tracking the current position relative
  to the enclosing frame and a chosen later call or finish. `BeforeBoundary.enterCall` exposes the real
  callee and its continuation. `BeforeBoundary.callNext` gives the return directly for a checked internal tree.
  `cpsStep_jump` follows an internal jump to its resolved entry while carrying its stack, memory, and world.
  `QuietPrefix a b` records that no instruction before `b` in the spine from `a` calls out or finishes.
  `QuietPrefix.findCall` and `QuietPrefix.boundary` transport the first call and a segment end.
  `WithQuietPrefix` carries this information through a `SpineStep` walk, and
  `SFunc.RunSpine.quietPrefix` gives it across a returning internal helper.
  The walk lemmas and `step_spine` need only `LoglessStep R`, which every `SpineStep R` is: the step
  passed over is also not a `LOG`.
- [`Blanc/Lift/LogStep.lean`](../Blanc/Lift/LogStep.lean) carries the frame's logs along a prefix walk, so a
  theorem can say exactly which events a finished frame emitted. Walk in `WithLogs L R`; `cpsPre_log_entry`
  passes a `LOG n` and appends its entry (address, topics, data) to `L`, `WithLogs.pass` carries `L` over a step
  with its own lemma, such as an `SSTORE`, and `WithLogs.staticcall` carries it over a `STATICCALL` with no
  premise on the callee. `Ends.returned` reads the substate at a `RETURN` and `Ends.stopped` at a `STOP`.
  `logs_of_quiet` and `logs_of_staticcall_next` are the underlying facts. [`Blanc/Lift/LiftControls.lean`](../Blanc/Lift/LiftControls.lean)
  has worked examples.
- [`Blanc/Lift/SpineJumpIn.lean`](../Blanc/Lift/SpineJumpIn.lean)

#### C9.7. Locate a lifted instruction relative to a frame

Use the predicate table for facts at many nodes. Context and incoming-edge lemmas recover the execution state at a single node.

- [`Blanc/Lift/SpineAll.lean`](../Blanc/Lift/SpineAll.lean) provides `PopBurn.branchStack`
  to recover a branch condition and the stack after the two popped operands.
- [`Blanc/Lift/SpineArguments.lean`](../Blanc/Lift/SpineArguments.lean)
  uses `SFunc.RunSpine.pushed_dup` to recover `two_inputs` or `three_inputs`
  after JUMPDEST, PUSH and DUP3 or DUP4. At an internal return, `ret_tail` gives the remaining
  stack and the unchanged world.
- [`Blanc/Lift/SpineContext.lean`](../Blanc/Lift/SpineContext.lean) supplies `step_contextRead`
  for `cpsStep_contextWord` when the opcode table reads a function of
  the call context, for example the block timestamp.
- [`Blanc/Lift/SpineHashes.lean`](../Blanc/Lift/SpineHashes.lean)
- [`Blanc/Lift/SpineIncoming.lean`](../Blanc/Lift/SpineIncoming.lean)
- [`Blanc/Lift/SpineOps.lean`](../Blanc/Lift/SpineOps.lean)
- [`Blanc/Lift/SpinePred.lean`](../Blanc/Lift/SpinePred.lean)
- [`Blanc/Lift/SpinePredTable.lean`](../Blanc/Lift/SpinePredTable.lean)

#### C9.8. Count stores or locate the first write

The storage and transient paths are separate. The key and prefix lemmas describe the operands at the store.

- [`Blanc/Lift/SpineStorage.lean`](../Blanc/Lift/SpineStorage.lean)
- [`Blanc/Lift/SpineTransient.lean`](../Blanc/Lift/SpineTransient.lean)
- [`Blanc/Lift/SpineStoreCount.lean`](../Blanc/Lift/SpineStoreCount.lean) bounds occurrences of
  selected next instructions on a certified spine. `isSStore` counts successful in-frame stores
  (`isSStore_iff` identifies `IsSStoreNode`). `checkStoreCountBounds` checks the entry bounds
  against the certificate. `SFunc.RunSpine.count_next_le` bounds the count up to an internal return
  when each counted node decodes to a `NextOp` other than `PC` and its executed instruction and
  tree continuation satisfy the marker. `count_next_le_of_stop` bounds the full spine of a stopping
  frame. `count_stores_le` and `count_stores_le_of_stop` specialize these bounds to `SSTORE`.
  `SFunc.RunPrefix.toSpine_of_stops` converts a certified prefix on a frame that stops,
  with a `toSpine_of_rawFinished` specialization for successful frames.
- [`Blanc/Lift/SpineStoreEffects.lean`](../Blanc/Lift/SpineStoreEffects.lean)
  uses `entriesWithEffects` and `Through.of_entry` to carry an invariant
  through an internal call graph. Prove each named helper's effect,
  including its terminating paths, and prove preservation on non-store
  steps. The check excludes other stores.
- [`Blanc/Lift/SpineStoreWalk.lean`](../Blanc/Lift/SpineStoreWalk.lean)
- [`Blanc/Lift/Store.lean`](../Blanc/Lift/Store.lean)
- [`Blanc/Lift/StoreCoverage.lean`](../Blanc/Lift/StoreCoverage.lean) characterizes a frame's stores.
  `spine_sstores_perm` derives an exact permutation of the successful in-frame stores
  from a count bound and a matching list of distinct observed witnesses. The permutation
  retains multiplicities. `StoreSite.ne_of_key_ne` separates two sites with different keys.
- [`Blanc/Lift/StoreKeys.lean`](../Blanc/Lift/StoreKeys.lean)
- [`Blanc/Lift/StorePath.lean`](../Blanc/Lift/StorePath.lean) defines
  `StorePath P a b` on the half-open spine segment from `a` to `b`. It excludes
  child calls and requires `P` at every store. Use `.step` at a known store,
  `.extend` through a returning helper, and `WithStorePath` to carry the path
  through quiet instructions in a prefix walk.
- [`Blanc/Lift/StorePrefix.lean`](../Blanc/Lift/StorePrefix.lean) provides
  `StoresToReturn P` for checking every executed store in a region, including
  paths that halt inside a helper. Use `.next` at a store, `.quiet` across
  a checked store-free region, `.halt` at a halt and `.done` at the frame boundary.
  Use `.storeQuietTail` for a final store followed by a checked store-free suffix.
  Use `.suffix` with `SFunc.storeSuffix` to skip straight-line instructions and
  checked store-free branch alternatives. Use `.callNext` to check an internal
  helper and the suffix after its return separately. The variants `.suffixAt`
  and `.callNextAt` retain the position in the root spine. `.suffixInv` carries
  an invariant across non-store steps and `.callNextEdge` also supplies the
  parent edge into the helper. `LocatedStores`
  carries this position through the steps of a prefix walk.
- [`Blanc/Lift/StorePrefixStack.lean`](../Blanc/Lift/StorePrefixStack.lean) adds
  `StoresToReturn.callStack` and `.storeStack` for proofs using the actual
  callee input and the stack remaining after a persistent write.
  `.storeStackAfter` also passes the executed store and its operands to the continuation.
  `.storeStackNext` additionally supplies the successor edge for induction on spine length.
- [`Blanc/Lift/StoresFirst.lean`](../Blanc/Lift/StoresFirst.lean)
- [`Blanc/Lift/WordStore.lean`](../Blanc/Lift/WordStore.lean) reads the changed slot and all other words from one persistent store via `WordStore.of_sstore`. The lemma `mapPre_addr_eq` recovers an address from equality of mapping preimages.

Exact axiom checks for this topic

- [`Blanc/Lift/SpineStoreCountAxioms.lean`](../Blanc/Lift/SpineStoreCountAxioms.lean)

#### C9.9. Find a call site and what it returns

Relate a call boundary to the reached site, the recorded caller and the words preserved on resumption.

- [`Blanc/Lift/CallBoundary.lean`](../Blanc/Lift/CallBoundary.lean)
- [`Blanc/Lift/CallKeep.lean`](../Blanc/Lift/CallKeep.lean)
- [`Blanc/Lift/CallKeepReach.lean`](../Blanc/Lift/CallKeepReach.lean)
- [`Blanc/Lift/CallKeepRun.lean`](../Blanc/Lift/CallKeepRun.lean)
- [`Blanc/Lift/CallKeepSite.lean`](../Blanc/Lift/CallKeepSite.lean)
- [`Blanc/Lift/CallKeepWorld.lean`](../Blanc/Lift/CallKeepWorld.lean)
- [`Blanc/Lift/CallOrigin.lean`](../Blanc/Lift/CallOrigin.lean) locates the actual
  internal call that returned to a certified continuation. The callee witness
  includes the local `SFunc.RunSpine`, matched callee frame, and preserved
  caller stack suffix. The independent batched checks are in
  [`Blanc/Lift/CallOriginCheck.lean`](../Blanc/Lift/CallOriginCheck.lean).
- [`Blanc/Lift/CallOriginCheck.lean`](../Blanc/Lift/CallOriginCheck.lean)
- [`Blanc/Lift/CallReturnControl.lean`](../Blanc/Lift/CallReturnControl.lean)
- [`Blanc/Lift/CallRunWords.lean`](../Blanc/Lift/CallRunWords.lean) gives `call_run_words` for
  any CALL which resumed on a fork without state gas. It recovers all seven
  operands even if the caller received an immediate refusal.
- [`Blanc/Lift/SpineCall.lean`](../Blanc/Lift/SpineCall.lean)

#### C9.10. Locate a successful return or finish

Use the located instruction as the endpoint of a prefix. The result and return lemmas describe the value observed by the caller.

- [`Blanc/Lift/LocatedFinish.lean`](../Blanc/Lift/LocatedFinish.lean) tracks the original
  frame while stepping from a prefix to its committed exit. Use
  `LocatedFinish.call` with a checked no-finish mask to obtain the actual
  returned subrun, `FinishAhead.returnWorld` at the final return and
  `FinishAhead.committed` to read off the resulting world property.
- [`Blanc/Lift/LocatedPrefix.lean`](../Blanc/Lift/LocatedPrefix.lean) gives `LocatedReturn`
  the cut instance for prefix walks.
- [`Blanc/Lift/LocatedReturn.lean`](../Blanc/Lift/LocatedReturn.lean) keeps a returning
  helper on its original frame spine. Use `step_to_hash` followed by
  `LocatedReturn.hashPair` to retain the observed preimage. Use
  `readMappingKeyLast` when the base word is already at offset 32.
  `LocatedReturn.callMemory` passes memory agreement into the callee
  along with context, stack, world and the callee's location.
  `LocatedReturn.call`, `.store` and `.logTopics` carry the continuation
  through a returning call, a persistent write and an event with a checked
  topic count. Use `.logThree` for the three-topic case.
  Use `.storeAt` to retain a `StoreSite` with the spine node, operands
  and both worlds of the individual write, including a same-value write.
  [`Blanc/Lift/LocatedWordStore.lean`](../Blanc/Lift/LocatedWordStore.lean) pairs the site
  with the corresponding `WordStore` for use after the helper returns.
- [`Blanc/Lift/LocatedWordStore.lean`](../Blanc/Lift/LocatedWordStore.lean)
- [`Blanc/Lift/SpineEnds.lean`](../Blanc/Lift/SpineEnds.lean)
- [`Blanc/Lift/SpineFinish.lean`](../Blanc/Lift/SpineFinish.lean)
- [`Blanc/Lift/SpineReturn.lean`](../Blanc/Lift/SpineReturn.lean) supplies `AtReturn Q`
  for walking a helper with a postcondition on the actual return node.
  Use `SFunc.RunSpine.noRet_some_false` with `entriesNoRet` and `noRet` when
  a reverting alternative contains a back edge to another program entry.
- [`Blanc/Lift/ClaimReturn.lean`](../Blanc/Lift/ClaimReturn.lean) extends `BinaryDispatch.LocatedClaim`
  with `resume` for inspecting both the callee and its continuation and
  `returned` for reading the root exit at a finishing RETURN.
- [`Blanc/Lift/ZeroResult.lean`](../Blanc/Lift/ZeroResult.lean) gives `Memory.zeroResult`
  for a caller writing zero at its free pointer and reloading the pointer.
  It suffices that the pointer is at least 96 or the word at byte zero
  is empty.

#### C9.11. Price an execution path

Check the correspondence between reached instructions and charges. Copy, delegate and reply costs have their own lemmas.

- [`Blanc/Lift/GasDelegate.lean`](../Blanc/Lift/GasDelegate.lean)
- For a run of selector comparisons, `GasDispatch.chain_miss` carries the stack,
  memory and exact gas through every failed comparison checked by `GasDispatch.chainOk`.
  See [`Blanc/Lift/GasDispatch.lean`](../Blanc/Lift/GasDispatch.lean).
- [`Blanc/Lift/GasReach.lean`](../Blanc/Lift/GasReach.lean)
- [`Blanc/Lift/GasWalk.lean`](../Blanc/Lift/GasWalk.lean)
- Account for `CODECOPY`, `SELFBALANCE`, `RETURNDATASIZE` or `EXTCODESIZE` in a forward gas
  calculation.
  [`Blanc/Lift/GasWalkCopy.lean`](../Blanc/Lift/GasWalkCopy.lean).
- `MCOPY` of any length: `Sh.mcopy` in a gas walk, `Forward.step_mcopy` for one step,
  `mcopy_opStep` at any program counter and `step_mcopy` from a run back to its effect, all in
  [`Blanc/Lift/McopyStep.lean`](../Blanc/Lift/McopyStep.lean). `CLZ` has the same four forms in
  [`Blanc/Lift/ClzStep.lean`](../Blanc/Lift/ClzStep.lean).
- [`Blanc/Lift/GasWalkPriced.lean`](../Blanc/Lift/GasWalkPriced.lean)
- [`Blanc/Lift/StaticCallStep.lean`](../Blanc/Lift/StaticCallStep.lean): a
  `STATICCALL` with any gas word and windows (`Sh.staticcall_step`), and the
  caller's state after a success, a revert and a halt.
- [`Blanc/Lift/PrecompileCall.lean`](../Blanc/Lift/PrecompileCall.lean): fill in a
  `PrecompileCallReady`, then cross the call with its `.sha256`, `.modexp`,
  `.pointEvaluation` or a failure rule.
- [`Blanc/Lift/GasWalkReply.lean`](../Blanc/Lift/GasWalkReply.lean)
- [`Blanc/Lift/GasWalkFinish.lean`](../Blanc/Lift/GasWalkFinish.lean): one walk for both
  directions. Take steps with the `pay_*` tactics: where the gas does not suffice the frame
  `Fails`, so the end of the walk holds at any gas. `Sh.delegate_finished` reads a finished frame
  back into the child of a `DELEGATECALL`, and `Sh.delegate_finishes` builds one, with the gas spent.
- [`Blanc/Chain/CallGrant.lean`](../Blanc/Chain/CallGrant.lean): `spawn_direct_code` gives the code
  and `spawn_gas_lt` the bound on the gas of a child whose calling instruction is not known.

#### C9.12. Identify a compiler idiom

Select the stack shuffle, exponent, arithmetic, recovery or push rule for the observed prefix.

- [`Blanc/Lift/PrefixExponent.lean`](../Blanc/Lift/PrefixExponent.lean) provides `cpsPre_exp`
  for an EXP step in a prefix walk with `SpineStep` and `SpineCut`.
- [`Blanc/Lift/PrefixShuffle.lean`](../Blanc/Lift/PrefixShuffle.lean) gives `cpsPre_dupInput`
  when a DUP source word becomes known only on success.
- [`Blanc/Lift/ShuffleInputs.lean`](../Blanc/Lift/ShuffleInputs.lean)
- [`Blanc/Lift/SolcCheckedMath.lean`](../Blanc/Lift/SolcCheckedMath.lean) proves exact natural
  results and world preservation at returns from Solidity arithmetic helpers.
  Use `credit_run` for local or shared epilogues, `debit_run` for direct
  subtraction and `debitViaMessage_run` with `debitMessage_run` for helpers
  that construct the error string before calling a second routine.
- [`Blanc/Lift/SolcPush.lean`](../Blanc/Lift/SolcPush.lean) provides `tag`, `byte` and
  `addressMask` for fixed pushes shared by Solidity instruction trees.
- [`Blanc/Lift/SolcRecovery.lean`](../Blanc/Lift/SolcRecovery.lean) gives `ready` for
  Solidity's ECRECOVER setup, including the cleared result slot and
  `Room` for all four input words. `returnBase` preserves the pointer
  at byte 64 across a successful call.

#### C9.13. Identify a creation failure

For a creation consider address collisions and the account installed at settlement.

- [`Blanc/Lift/CreationCollision.lean`](../Blanc/Lift/CreationCollision.lean)
- [`Blanc/Lift/CreationSettle.lean`](../Blanc/Lift/CreationSettle.lean)

#### C9.14. Say what a program does without gas, and carry it both ways

One evaluation of a tree serves a run read back and a run built forward. The gas is one number, a
bound that leaves out memory growth, and it matters only forward.

- [`Blanc/Lift/EvalBase.lean`](../Blanc/Lift/EvalBase.lean) defines `Core` (stack, memory,
  return data), `Act` (a hash or a call made), `Quiet` (an instruction's effect at every gas) and
  `CallRule` (what is known of the calls, with `SoundIn` for reading back and `Live` for running
  forward).
- [`Blanc/Lift/Eval.lean`](../Blanc/Lift/Eval.lean) defines `SFunc.Eval` on lifted trees. Failing ends
  may be summarised as `stuck` at no cost.
- [`Blanc/Lift/Quiet.lean`](../Blanc/Lift/Quiet.lean) has one `Quiet` fact per instruction. Take `Quiet.word` for
  a table row it does not name.
- [`Blanc/Lift/EvalBack.lean`](../Blanc/Lift/EvalBack.lean) (`SFunc.Eval.back`) and
  [`Blanc/Lift/SiteIn.lean`](../Blanc/Lift/SiteIn.lean) (`Cert.eval_back`) read a run back: the frame ends as
  the evaluation says and every listed act is found among `everywhere (tried T.run)`.
- [`Blanc/Lift/EvalForth.lean`](../Blanc/Lift/EvalForth.lean) (`Cert.eval_forth`) runs a certified program with
  enough gas. Get its premise `Cert.Runs` from `Cert.runs_of_dests`.
- [`Blanc/Lift/EvalPlace.lean`](../Blanc/Lift/EvalPlace.lean): to run forward from a premise on the
  calls of one run `T`, take `Place.visited T` as the `V` of `CallRule.LiveAt V`; otherwise
  `Place.anywhere`, with `CallRule.Live.at`. `Visited.call` finds a call of `T` in its activity.
- [`Blanc/Lift/EvalCalls.lean`](../Blanc/Lift/EvalCalls.lean) gives the call rules for SHA-256, MODEXP, point
  evaluation, a contract with an evaluation of its own (`CallRule.contract`) and one of which only
  the replies are known (`CallRule.oracle`), all sound for reading back.
  [`Blanc/Lift/EvalCallsForth.lean`](../Blanc/Lift/EvalCallsForth.lean) answers them forward. A premise on
  the calls of one run becomes one on the callee by `ServedAt.of_run`. For a certified callee
  use `Cert.calleeSound` and `Cert.calleeLive`.
- [`Blanc/Lift/EvalTold.lean`](../Blanc/Lift/EvalTold.lean): `SFunc.EvalAll` is the evaluation that leaves
  no act out, with `toEval` to the other. By `Cert.eval_told` every hash and call in the activity of
  a finished frame, at any depth, is one it lists. Call rules must say the same (`CallRule.ToldIn`),
  which the oracle rule cannot.
- [`Blanc/Lift/SymTactic.lean`](../Blanc/Lift/SymTactic.lean) (`sym_run`) moves an evaluation goal over the
  straight code and branches of a lifted program, and leaves one goal for each place where the walk stops. The
  walk itself is in [`Blanc/Lift/SymRun.lean`](../Blanc/Lift/SymRun.lean) and proved sound in
  [`Blanc/Lift/SymSound.lean`](../Blanc/Lift/SymSound.lean) (`walk_sound`); its words and memory are in
  [`Blanc/Lift/SymExp.lean`](../Blanc/Lift/SymExp.lean) and [`Blanc/Lift/SymMem.lean`](../Blanc/Lift/SymMem.lean),
  and the rules for calls and ends in [`Blanc/Lift/SymCall.lean`](../Blanc/Lift/SymCall.lean).
- [`Blanc/Lift/PlainCall.lean`](../Blanc/Lift/PlainCall.lean) goes from a call to the run of its code
  and back: `IsPlain.enters`, `finished_of_reply`, `returnsWithin_of_exit`. Between them stand
  `Cert.eval_back` and `Cert.eval_forth`.
- [`Blanc/Chain/StaticWorld.lean`](../Blanc/Chain/StaticWorld.lean): `WorldKept`, what static code of unknown
  contracts keeps of the world.
- [`Blanc/NativePilot/Compiler/Eval.lean`](../Blanc/NativePilot/Compiler/Eval.lean) states the same relation for
  native programs, `FuncOpt.Eval`.
- The axiom checks are in [`Blanc/Lift/EvalAxioms.lean`](../Blanc/Lift/EvalAxioms.lean).
- For a native program, [`Blanc/NativePilot/Compiler/EvalBack.lean`](../Blanc/NativePilot/Compiler/EvalBack.lean)
  (`ProgOpt.eval_back`) and [`Blanc/NativePilot/Compiler/EvalForth.lean`](../Blanc/NativePilot/Compiler/EvalForth.lean)
  (`ProgOpt.eval_forth`) are the two ways between an evaluation and a run of the compiled bytes. Both
  read the layout of the bytes from [`Blanc/NativePilot/Compiler/EvalLayout.lean`](../Blanc/NativePilot/Compiler/EvalLayout.lean).
- To walk native code with `sym_run`, use its routines as trees:
  [`Blanc/NativePilot/Compiler/EvalLift.lean`](../Blanc/NativePilot/Compiler/EvalLift.lean) turns an
  `SFunc.Eval` of the trees into a `FuncOpt.Eval` of the program (`FitsAll.evaluates`).
  `routine_table` of [`Blanc/NativePilot/Compiler/EvalTable.lean`](../Blanc/NativePilot/Compiler/EvalTable.lean) declares the code and
  the trees of a linked program under the names of its blocks, with the kernel's check of both.

## L — concentrated liquidity

### L1. Compute the amount on one side of a position

The principal formula uses square-root prices, fixed-width arithmetic and rounding. The case lemmas separate the position's location relative to the price.

- [`Blanc/CL/Principal.lean`](../Blanc/CL/Principal.lean)
- Split `principalSigned` by the sign of the liquidity change, including zero. Use
  `swapCredits_congr` to compare credits when fee-growth fields differ.
  [`Blanc/CL/PrincipalCases.lean`](../Blanc/CL/PrincipalCases.lean),
  [`Blanc/CL/SwapCreditsCongr.lean`](../Blanc/CL/SwapCreditsCongr.lean).
- [`Blanc/CL/FullMath.lean`](../Blanc/CL/FullMath.lean)
- [`Blanc/CL/SqrtPriceMath.lean`](../Blanc/CL/SqrtPriceMath.lean)
- [`Blanc/CL/NextPrice.lean`](../Blanc/CL/NextPrice.lean)
- [`Blanc/CL/Width.lean`](../Blanc/CL/Width.lean)

### L2. Convert between ticks and prices

The forward and inverse results meet at the price bracket. The word, logarithm and power bounds supply the intermediate estimates.

- [`Blanc/CL/TickMath.lean`](../Blanc/CL/TickMath.lean)
- [`Blanc/CL/TickMathForward.lean`](../Blanc/CL/TickMathForward.lean)
- [`Blanc/CL/TickMathInverse.lean`](../Blanc/CL/TickMathInverse.lean)
- [`Blanc/CL/TickMathBracket.lean`](../Blanc/CL/TickMathBracket.lean)
- [`Blanc/CL/TickMathMono.lean`](../Blanc/CL/TickMathMono.lean)
- [`Blanc/CL/TickMathPowCert.lean`](../Blanc/CL/TickMathPowCert.lean)
- [`Blanc/CL/TickMathLogSandwich.lean`](../Blanc/CL/TickMathLogSandwich.lean)
- [`Blanc/CL/TickMathRevert.lean`](../Blanc/CL/TickMathRevert.lean)
- [`Blanc/CL/TickMathWord.lean`](../Blanc/CL/TickMathWord.lean)
- [`Blanc/CL/TickMathChunkProbe.lean`](../Blanc/CL/TickMathChunkProbe.lean)
- [`Blanc/CL/TickBitmap.lean`](../Blanc/CL/TickBitmap.lean)

### L3. Identify a swap step's charges and growth

Read the fee laws alongside the step amounts and the full swap. The fuel bound is separate from the arithmetic of one step.

- [`Blanc/CL/Swap.lean`](../Blanc/CL/Swap.lean)
- [`Blanc/CL/SwapMath.lean`](../Blanc/CL/SwapMath.lean)
- [`Blanc/CL/StepAmounts.lean`](../Blanc/CL/StepAmounts.lean)
- [`Blanc/CL/StepLaws.lean`](../Blanc/CL/StepLaws.lean)
- [`Blanc/CL/SwapInside.lean`](../Blanc/CL/SwapInside.lean)
- [`Blanc/CL/SwapFuel.lean`](../Blanc/CL/SwapFuel.lean)
- [`Blanc/CL/SwapCreditsCongr.lean`](../Blanc/CL/SwapCreditsCongr.lean)
- [`Blanc/CL/FeeGrowth.lean`](../Blanc/CL/FeeGrowth.lean)
- [`Blanc/CL/FeeLaws.lean`](../Blanc/CL/FeeLaws.lean)

### L4. Relate storage to the model

Use the state, invariant, refinement and operation definitions before applying the laws for a particular update.

- [`Blanc/CL/Model/State.lean`](../Blanc/CL/Model/State.lean)
- [`Blanc/CL/Model/Bitmap.lean`](../Blanc/CL/Model/Bitmap.lean)
- [`Blanc/CL/Model/Bridge.lean`](../Blanc/CL/Model/Bridge.lean)
- [`Blanc/CL/Model/Ops.lean`](../Blanc/CL/Model/Ops.lean)
- [`Blanc/CL/Model/OpsWF.lean`](../Blanc/CL/Model/OpsWF.lean)
- [`Blanc/CL/Model/Laws.lean`](../Blanc/CL/Model/Laws.lean)
- [`Blanc/CL/Model/Export.lean`](../Blanc/CL/Model/Export.lean)
- [`Blanc/CL/Model/RefinesWitness.lean`](../Blanc/CL/Model/RefinesWitness.lean)

### L5. Change a position's liquidity

Construction, framing, charge and preservation lemmas cover the transition from the old model to the new one.

- [`Blanc/CL/Model/ModifyBuild.lean`](../Blanc/CL/Model/ModifyBuild.lean)
- [`Blanc/CL/Model/ModifyFrame.lean`](../Blanc/CL/Model/ModifyFrame.lean)
- [`Blanc/CL/Model/ModifyLaw.lean`](../Blanc/CL/Model/ModifyLaw.lean)
- [`Blanc/CL/Model/ModifyLiquidityCharge.lean`](../Blanc/CL/Model/ModifyLiquidityCharge.lean)
- [`Blanc/CL/Model/ModifyLiquidityLaw.lean`](../Blanc/CL/Model/ModifyLiquidityLaw.lean)
- [`Blanc/CL/Model/ModifyWF.lean`](../Blanc/CL/Model/ModifyWF.lean)

### L6. Carry a swap through a tick crossing

Distinguish leftward from rightward movement. A stretch connects a sequence of individual steps to the swap law.

- [`Blanc/CL/Model/StepLaw.lean`](../Blanc/CL/Model/StepLaw.lean)
- [`Blanc/CL/Model/Stretch.lean`](../Blanc/CL/Model/Stretch.lean)
- [`Blanc/CL/Model/Crossing.lean`](../Blanc/CL/Model/Crossing.lean)
- [`Blanc/CL/Model/SwapSpec.lean`](../Blanc/CL/Model/SwapSpec.lean)
- [`Blanc/CL/Model/SwapStepLeft.lean`](../Blanc/CL/Model/SwapStepLeft.lean)
- [`Blanc/CL/Model/SwapStepRight.lean`](../Blanc/CL/Model/SwapStepRight.lean)
- [`Blanc/CL/Model/SwapStretch.lean`](../Blanc/CL/Model/SwapStretch.lean)
- [`Blanc/CL/Model/SwapRun.lean`](../Blanc/CL/Model/SwapRun.lean)
- [`Blanc/CL/Model/SwapSim.lean`](../Blanc/CL/Model/SwapSim.lean)
- [`Blanc/CL/Model/SwapWF.lean`](../Blanc/CL/Model/SwapWF.lean)
- [`Blanc/CL/Model/SwapLaw.lean`](../Blanc/CL/Model/SwapLaw.lean)

### L7. Inspect arithmetic checks and model examples

The comparison and vector modules identify the inputs and the checks that use them.

- [`Blanc/CL/Checks.lean`](../Blanc/CL/Checks.lean)
- [`Blanc/CL/Compare.lean`](../Blanc/CL/Compare.lean)
- [`Blanc/CL/Model/Controls.lean`](../Blanc/CL/Model/Controls.lean)
- [`Blanc/CL/Model/ControlsOp.lean`](../Blanc/CL/Model/ControlsOp.lean)
- [`Blanc/CL/Model/VectorData.lean`](../Blanc/CL/Model/VectorData.lean)
- [`Blanc/CL/Model/VectorCheck.lean`](../Blanc/CL/Model/VectorCheck.lean)

## Common-library-first workflow

A needed definition, lemma, tactic, or instance has a **generic shape** when
its statement nowhere mentions the contract immediately being worked on — when
that contract's own names could be abstracted away without changing what it
says. Every generic-shaped need triggers this workflow. It is the standing
default for all Blanc work, not per-goal advice, and it exists because the
point of each new contract is to leave the common library stronger than it
found it, not merely to add the contract.

1. **Search before writing.** Follow the branches above, search the
   declarations themselves, and run `blanc_suggest` at the goal. A `blanc_suggest`
   no-match is not evidence that no shared declaration exists; the registry
   branches and declaration search are the authority on existence.
2. **Found in a shared module: use it.** When a close variant exists but is
   too narrow, generalize the shared declaration in place, provided every
   existing proof still elaborates — verify with the build and the repository
   gates. A generalization that would force consumer rewrites is a design
   change to surface, not a silent rewrite.
3. **Found only in another contract's module: hoist it first, then use it.**
   Move it to a shared module below every consumer, rename away any
   contract-claiming name (the `wbsum` → `balSum` example in `README.md`,
   *Module hierarchy: contracts are siblings*), remove the contract-local
   copy, and use it through the shared owner. Never import a sibling contract
   to reach it; `scripts/check-layering.sh` fails that import in either
   direction.
4. **Found nowhere: build it in the common library, then use it.** The
   generic shape that motivated the search is the placement decision — a new
   generic declaration is born in a shared module, not in the contract that
   first needed it. Place it in the **narrowest shared owner**: the lowest
   shared module below every consumer, or a new small module imported only by
   its consumers. A hub — a module more than 500 production modules import,
   for example a broadly imported core module — is not a default destination: every line it gains is re-elaborated
   by all of its dependents, and `scripts/check-proof-module-size.sh` blocks a
   hub's growth past its ceiling. The same rule applies when hoisting (step 3).
5. **Close with discoverability.** Every common-library addition or change —
   built, generalized, or hoisted — updates this registry in the same change:
   add the declaration to the narrowest branch above (or add a sub-branch),
   and when a reliable goal shape exists, register a goal-sensitive recipe in
   `scripts/proof-recipes.toml` and regenerate the surfaces
   (`python3 scripts/generate-proof-recipes.py --write`). Verify with
   `scripts/check-proof-recipes.sh --base main`. Discoverability closure is
   part of the change that touched the library, not a follow-up task.

Do not add a contract module as a registry destination: that is evidence the
declaration has not yet reached its common owner.

The workflow is enforced as well as documented, and this section is the map
of that machinery: [`scripts/check-layering.sh`](../scripts/check-layering.sh)
owns placement (no cross-contract import, no shared module importing a
contract); [`scripts/check-proof-recipes.sh`](../scripts/check-proof-recipes.sh)
keeps the recipe registry and its generated surfaces synchronized, and reports
byte-identical declaration copies and unregistered local selector tables among
changed declarations; and
[`scripts/check-proof-duplication.sh`](../scripts/check-proof-duplication.sh)
holds the shrink-only textual-duplication baseline. A red row from any of them
usually means a step above was skipped. Bytecode-segment sharing between call
sites is a separate, opt-in mechanism with its own guide outside this
repository; nothing in this workflow requires it.

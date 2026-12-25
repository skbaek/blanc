#!/usr/bin/env python3
"""Import-hierarchy gate: Blanc's contracts must stay siblings.

Enforces the rule stated in README.md, "Module hierarchy: contracts are
siblings" -- every contract's program, compiled-bytes and property modules sit
at the same level of the import hierarchy, and no contract's module imports
another contract's, in either direction, at any layer.

Seven checks, all falsifiable, all exercised by negative controls:

  1. Classification is total. Every Lean module in the repository appears in
     the table below, wherever it sits in the tree -- discovery is recursive
     precisely so a module cannot escape by moving into a subdirectory. An
     unclassified module FAILS the gate rather than being skipped -- otherwise
     contract #3 could be added and silently escape the rule, which is the
     vacuity this gate exists to prevent.
  2. No cross-contract import. A contract module importing a module owned by a
     different contract is the defect the rule names: the imported thing was
     never that contract's property, and belongs upstream.
  3. No inverted import. A shared module importing a contract module would put
     an upstream layer below a contract -- the same break, other direction.
  4. The composition stratum is strictly downstream. A `Blanc/Composition/*`
     module is the one place a theorem may name two or more contract families
     at once. Each COMPOSITION entry declares its contract families: it may
     import shared modules, those families, and compositions whose declared
     families are a subset of its own. Declarations fail closed on malformed,
     empty, duplicate or unknown families; total classification rejects a
     missing entry. The relation is one-way: no shared module and no contract module may import
     composition, and composition may not import a root. Roots aggregate
     composition, never the reverse.

  5. A shared facility that an active proof recipe owns is reachable from the
     need-first registry. `docs/COMMON_API.md` is the entry point an author is
     told to consult before writing a contract-local helper, and
     `scripts/proof-recipes.toml` is what `blanc_suggest` reads; a
     contract-neutral module named by one and not the other is a facility that
     exists without being findable, which is the defect S8 names. So every
     active recipe whose `owner_module` this table classifies SHARED must have
     its module path cited in `docs/COMMON_API.md` (missing entry), and every
     `Blanc/*.lean` path `docs/COMMON_API.md` cites must exist on disk (stale
     entry). Both directions fail closed, and both populations are non-empty by
     assertion, so a registry or a registry section reworded out of this
     check's sight FAILS rather than passing green over nothing.

     This check is deliberately narrow. It asks whether a shared facility with
     a recipe has a registry entry at all; it does not judge whether the entry
     is a good one, and it is not a similarity detector over the corpus. It
     lives here because the SHARED classification below is the repository's own
     statement that a module is contract-neutral and reusable, and that is
     exactly the population the obligation attaches to.

  6. Every module classified SHARED is reachable from the need-first registry.
     Check 5 attaches its obligation to the *recipe* population, so a shared
     facility that owns no recipe escapes it entirely: `Blanc/SymbolicProgram.lean`
     shipped as a 1,091-line SHARED module with no `docs/COMMON_API.md` entry
     and no recipe, and check 5 reported green over it because it had nothing
     to bind. That is the gap this check closes. The SHARED classification in
     the table below is the repository's own statement that a module is
     contract-neutral and reusable; the discovery obligation therefore attaches
     to that statement directly, not to whether someone also wrote a recipe.

     A shared module satisfies this check when `docs/COMMON_API.md` cites its
     path inside the need-first tree: the Root section or a need section
     (`## E — ...` through `## C — ...`), outside fenced code. A citation only
     in the preamble, the closing workflow, or a tail appended below every
     need branch does not count, because no branch leads to it (check 5's
     missing-entry direction uses the same rule; its stale-entry direction
     still reads every citation). The only other way out is `DISCOVERY_EXEMPT` below, which names each
     unreachable shared module together with the concrete reason it is not a
     facility an author could be told to find -- a compatibility re-export that
     declares nothing, the registry's own machinery, or a negative-control
     fixture. That table is checked in both directions: an exemption for a
     module that is no longer shared, no longer present, or now cited FAILS, so
     it prunes itself and cannot quietly absorb the next shipped facility.

     Note what this check is not. It does not require a recipe (step 5 of
     `docs/COMMON_API.md`'s own workflow makes a recipe conditional on a
     reliable goal shape existing), it does not judge the quality of an entry,
     and it is not a similarity detector: it binds exactly the
     SHARED-registration-to-registry-entry relation and nothing else. An
     ordinary edit to a shared file that is already cited is unaffected.
  7. The generated shared-module inventory is current. `docs/MODULE_INVENTORY.md`
     lists every SHARED module with its own header summary and the registry
     branches citing it; `scripts/generate-module-inventory.py` renders it from
     this table, the modules' headers and `docs/COMMON_API.md`, and the gate
     byte-compares the committed file with that rendering. A hand edit, a new
     or reclassified shared module, a changed module summary, or a moved
     registry citation without `--write` FAILS.

Roots (Blanc.lean, Main.lean) exist to import everything and are exempt from 2,
3 and 4 as importers, never from 1, and are outside 5, 6 and 7.

Check 4 is what keeps 2 honest once a cross-family theorem exists: without an
explicit downstream stratum the only ways to state one are an inverted import,
a cross-contract import, or hiding it in a root, and the third is invisible to
this gate by construction.

Needs no Lean toolchain, no build and no network: it reads committed .lean
files only, so it runs identically here and in CI.

Import recognition is intentionally limited to Lean's module header.  It follows
the Lean 4.32.1 header grammar: optional `module` and `prelude` directives,
then `public? meta? import all? identWithPartialTrailingDot` commands.  The
reader handles nested comments, quoted identifier components, and whitespace
across physical lines; it stops at the first non-header command.  An
unterminated header block comment or string, an incomplete trailing-dot name,
or a semantically disallowed modifier combination fails the gate closed rather
than producing a partial import list.

Usage: scripts/check-layering.sh [--root DIR]

--root overrides the repository root (default: the parent of scripts/). It
exists so a negative control can point the gate at a mutated copy of the tree
without touching the committed one.

CLI contract: exit 0 if and only if the gate passes; output ends with one
unambiguous verdict line.
"""

import os
import re
import sys
import tomllib

# ---------------------------------------------------------------------------
# The module classification. This is the part no script can infer, so it is
# stated here; ADDING A CONTRACT MEANS ADDING A LINE TO `CONTRACTS`, and that
# is the moment the rule starts binding it. Module names are as written in
# `import Blanc.X`; `Blanc.lean` itself is spelled "Blanc".
#
# Deliberately hardcoded rather than read from a committed manifest file: one
# file, no data/code drift. If a future contract makes this table unwieldy,
# lifting it back out to `scripts/contract-modules.txt` is a small change.
# ---------------------------------------------------------------------------

SHARED = [
    "CL.Checks",
    "CL.Compare",
    "CL.FeeGrowth",
    "CL.FeeLaws",
    "CL.FullMath",
    "CL.Model.Bitmap",
    "CL.Model.Bridge",
    "CL.Model.Controls",
    "CL.Model.ControlsOp",
    "CL.Model.Crossing",
    "CL.Model.Export",
    "CL.Model.Laws",
    "CL.Model.ModifyBuild",
    "CL.Model.ModifyFrame",
    "CL.Model.ModifyLaw",
    "CL.Model.ModifyLiquidityCharge",
    "CL.Model.ModifyLiquidityLaw",
    "CL.Model.ModifyWF",
    "CL.Model.Ops",
    "CL.Model.OpsWF",
    "CL.Model.RefinesWitness",
    "CL.Model.State",
    "CL.Model.StepLaw",
    "CL.Model.Stretch",
    "CL.Model.SwapLaw",
    "CL.Model.SwapRun",
    "CL.Model.SwapSim",
    "CL.Model.SwapSpec",
    "CL.Model.SwapStepLeft",
    "CL.Model.SwapStepRight",
    "CL.Model.SwapStretch",
    "CL.Model.SwapWF",
    "CL.Model.VectorCheck",
    "CL.Model.VectorData",
    "CL.NextPrice",
    "CL.Principal",
    "CL.PrincipalCases",
    "CL.SqrtPriceMath",
    "CL.StepAmounts",
    "CL.StepLaws",
    "CL.Swap",
    "CL.SwapCreditsCongr",
    "CL.SwapFuel",
    "CL.SwapInside",
    "CL.SwapMath",
    "CL.TickBitmap",
    "CL.TickMath",
    "CL.TickMathBracket",
    "CL.TickMathChunkProbe",
    "CL.TickMathForward",
    "CL.TickMathInverse",
    "CL.TickMathLogSandwich",
    "CL.TickMathMono",
    "CL.TickMathPowCert",
    "CL.TickMathRevert",
    "CL.TickMathWord",
    "CL.Width",
    "Chain.Account",
    "Chain.AddrWords",
    "Chain.AdjacentPairs",
    "Chain.BodyStorageCarry",
    "Chain.BodyStorageCarryAxioms",
    "Chain.CallEntryWarm",
    "Chain.CallEntryWarmAxioms",
    "Chain.CallFreeKeeps",
    "Chain.CallGrant",
    "Chain.CallOutcome",
    "Chain.CallsWithin",
    "Chain.CallsWithinAxioms",
    "Chain.CalldataFloor",
    "Chain.CodeHistoryBody",
    "Chain.CodeHistoryConstructor",
    "Chain.CodeHistoryDeletion",
    "Chain.CodeHistoryEffects",
    "Chain.CodeHistoryEventOrder",
    "Chain.CodeHistoryFrame",
    "Chain.CodeHistoryInterior",
    "Chain.CodeHistoryNoDeletion",
    "Chain.CodeHistoryOperationCut",
    "Chain.CodeHistoryOperationInput",
    "Chain.CodeHistoryPlaces",
    "Chain.CodeHistoryRootCut",
    "Chain.CodeHistoryRoute",
    "Chain.CodeHistorySchedule",
    "Chain.CodeHistorySettlementCut",
    "Chain.CodeHistoryStateCut",
    "Chain.CodeHistoryTop",
    "Chain.CodeHistoryTopCut",
    "Chain.CodeHistoryTopSuffix",
    "Chain.CodeHistoryVisits",
    "Chain.CodeKeeps",
    "Chain.CodePersists",
    "Chain.CodePersistsAxioms",
    "Chain.CodelessBody",
    "Chain.CodelessBodyAxioms",
    "Chain.CodelessCaller",
    "Chain.CodelessCallerAxioms",
    "Chain.CodelessCount",
    "Chain.CodelessCountAxioms",
    "Chain.CodelessEntry",
    "Chain.CodelessEntryAxioms",
    "Chain.CodelessHistory",
    "Chain.CodelessHistoryAxioms",
    "Chain.CodelessRun",
    "Chain.CodelessSpan",
    "Chain.CodelessSpanAxioms",
    "Chain.CodelessTransaction",
    "Chain.CodelessTransactionAxioms",
    "Chain.DelegateClosed",
    "Chain.DelegateClosedAxioms",
    "Chain.DelegateOperand",
    "Chain.DelegateOperandAxioms",
    "Chain.DelegateRouted",
    "Chain.DelegateRun",
    "Chain.DelegateSpine",
    "Chain.DelegateSpineAxioms",
    "Chain.DeletionWord",
    "Chain.DeletionWordAxioms",
    "Chain.DidCallSites",
    "Chain.DoneCallFacts",
    "Chain.EcrecoverResult",
    "Chain.Ether",
    "Chain.EtherEnterFacts",
    "Chain.EtherHistoryBalance",
    "Chain.EtherHistoryCalls",
    "Chain.EtherHistoryEntry",
    "Chain.EtherHistoryFrames",
    "Chain.EtherHistoryScans",
    "Chain.EtherHistoryTerminal",
    "Chain.EtherHistoryTrace",
    "Chain.EtherMoves",
    "Chain.EverywhereByMem",
    "Chain.EverywhereByMemAxioms",
    "Chain.FieldInverse",
    "Chain.ForkHistory",
    "Chain.ForkHistoryAxioms",
    "Chain.FrameFacts",
    "Chain.FrameInProgress",
    "Chain.FrameWindowFacts",
    "Chain.HashPremise",
    "Chain.HashPremiseFacts",
    "Chain.History",
    "Chain.HistoryBlockContext",
    "Chain.HistoryBlockContextAxioms",
    "Chain.HistoryFrameSizes",
    "Chain.HistoryFrames",
    "Chain.HistoryFromBlock",
    "Chain.HistoryFromBlockAxioms",
    "Chain.HistoryInProgress",
    "Chain.MainnetForks",
    "Chain.MappingWords",
    "Chain.MemberPlaces",
    "Chain.MemberPlacesAxioms",
    "Chain.MessageTransient",
    "Chain.ModexpResult",
    "Chain.NestedCallRecord",
    "Chain.NestedCallRecordAxioms",
    "Chain.NoFault",
    "Chain.NoFaultAxioms",
    "Chain.NoFaultPrecompile",
    "Chain.NoFaultRun",
    "Chain.NoFaultSpawn",
    "Chain.NodeKindFacts",
    "Chain.NonceBody",
    "Chain.NonceBodyAxioms",
    "Chain.NonceCodeless",
    "Chain.NonceCodelessAxioms",
    "Chain.NoncePrepare",
    "Chain.NoncePrepareAxioms",
    "Chain.NonceRange",
    "Chain.NonceRangeAxioms",
    "Chain.NonceRun",
    "Chain.NonceRunAxioms",
    "Chain.NonceSettlement",
    "Chain.NonceSettlementAxioms",
    "Chain.NonceTransaction",
    "Chain.NonceTransactionAxioms",
    "Chain.PlaceCarry",
    "Chain.PlaceCarryAxioms",
    "Chain.PlaceDestruct",
    "Chain.PlaceDestructAxioms",
    "Chain.PlaceHistory",
    "Chain.PlaceHistoryAxioms",
    "Chain.PlaceJoint",
    "Chain.PlaceJointAxioms",
    "Chain.PlaceRange",
    "Chain.PlaceRangeAxioms",
    "Chain.PlaceVisits",
    "Chain.PlaceVisitsAxioms",
    "Chain.PlaceVisitsD",
    "Chain.PlaceVisitsDAxioms",
    "Chain.PlainBalance",
    "Chain.PlainHistory",
    "Chain.PlainHistoryAxioms",
    "Chain.PlainKept",
    "Chain.PlainPersists",
    "Chain.PlainPersistsAxioms",
    "Chain.PointEvaluationResult",
    "Chain.PointPairs",
    "Chain.PrecompileEntry",
    "Chain.PremiseAlong",
    "Chain.Recipients",
    "Chain.RecipientsFacts",
    "Chain.ReturnStorage",
    "Chain.Rollback",
    "Chain.Root",
    "Chain.RootCallerCode",
    "Chain.RootDeletion",
    "Chain.RootDeletionAxioms",
    "Chain.RootSender",
    "Chain.RootTarget",
    "Chain.RootTargetAxioms",
    "Chain.RunFacts",
    "Chain.ScanAllow",
    "Chain.ScanFrames",
    "Chain.ScanFramesFacts",
    "Chain.ScanMarkers",
    "Chain.ScanRollback",
    "Chain.ScanRootedSites",
    "Chain.ScanStatic",
    "Chain.ScanStep",
    "Chain.ScanUndo",
    "Chain.ScanUndoPlaces",
    "Chain.ScanWindow",
    "Chain.Secp256k1.Curve",
    "Chain.Secp256k1.CurveAxioms",
    "Chain.Secp256k1.FieldBridge",
    "Chain.Secp256k1.FieldBridgeAxioms",
    "Chain.Secp256k1.Jacobian",
    "Chain.Secp256k1.JacobianAdd",
    "Chain.Secp256k1.JacobianAddAxioms",
    "Chain.Secp256k1.JacobianAffine",
    "Chain.Secp256k1.JacobianAffineAxioms",
    "Chain.Secp256k1.JacobianAxioms",
    "Chain.Secp256k1.JacobianGroup",
    "Chain.Secp256k1.JacobianGroupAxioms",
    "Chain.Secp256k1.JointMul",
    "Chain.Secp256k1.JointMulAxioms",
    "Chain.Secp256k1.Primes",
    "Chain.Secp256k1.PrimesAxioms",
    "Chain.Secp256k1.Recover",
    "Chain.Secp256k1.RecoverAxioms",
    "Chain.Secp256k1.Signing",
    "Chain.Secp256k1.SigningAxioms",
    "Chain.Secp256k1.TxSigning",
    "Chain.Secp256k1.TxSigningAxioms",
    "Chain.SegmentBridge",
    "Chain.SegmentBridgeCover",
    "Chain.SegmentBridgeEnd",
    "Chain.SegmentBridgeReturn",
    "Chain.SegmentBridgeRoot",
    "Chain.SegmentBridgeVisits",
    "Chain.SegmentPlaces",
    "Chain.SegmentScan",
    "Chain.SegmentScanBalance",
    "Chain.SegmentScanSites",
    "Chain.SettleKept",
    "Chain.SettleKeptAxioms",
    "Chain.Sha256Result",
    "Chain.SiteFacts",
    "Chain.SlotOffset",
    "Chain.Slots",
    "Chain.SpawnCaller",
    "Chain.SpawnFinished",
    "Chain.SpawnFinishedAxioms",
    "Chain.SpineBridge",
    "Chain.SpineBridgeFacts",
    "Chain.SpineCallRecord",
    "Chain.SpineCarry",
    "Chain.SpineCarryAxioms",
    "Chain.SpineInvariant",
    "Chain.SpineItems",
    "Chain.SpineItemsAxioms",
    "Chain.SpineMembership",
    "Chain.SpineNodes",
    "Chain.SpinePrefixEdges",
    "Chain.SpineStep",
    "Chain.SpineVisitBounds",
    "Chain.StaticCallFacts",
    "Chain.StaticCallLogs",
    "Chain.StaticSubtree",
    "Chain.StaticWorld",
    "Chain.StepRecords",
    "Chain.StorageCarry",
    "Chain.StorageCarryAxioms",
    "Chain.StorageCarryQuiet",
    "Chain.StorageCarryQuietAxioms",
    "Chain.StorageWord",
    "Chain.SystemCallsQuiet",
    "Chain.TokenPremise",
    "Chain.TopLevelFacts",
    "Chain.TransferSelector",
    "Chain.TransientKept",
    "Chain.TransientKeptCode",
    "Chain.TransientRestored",
    "Chain.TriedCallFrames",
    "Chain.TriedCallFramesAxioms",
    "Chain.TriedCallSites",
    "Chain.TriedCallSitesAxioms",
    "Chain.VisitNodes",
    "Chain.VisitNodesAxioms",
    "Chain.WordBytes",
    "Chain.WordsHistoryMessage",
    "Chain.WordsHistoryScans",
    "Chain.WordsHistorySettlement",
    "Chain.WordsHistoryTrace",
    "CodeTrie",
    "LeadingZeros",
    "Lift.Abs",
    "Lift.AbsSound",
    "Lift.AddressMask",
    "Lift.AllocatedMemory",
    "Lift.Basic",
    "Lift.BinaryDispatch",
    "Lift.BytesWindow",
    "Lift.CallBoundary",
    "Lift.CallDataTrack",
    "Lift.CallDataTrackOrder",
    "Lift.CallDataTrackPrior",
    "Lift.CallDataTrackReport",
    "Lift.CallDataTrackRun",
    "Lift.CallDataTrackStep",
    "Lift.CallKeep",
    "Lift.CallKeepReach",
    "Lift.CallKeepRun",
    "Lift.CallKeepSite",
    "Lift.CallKeepWorld",
    "Lift.CallOrigin",
    "Lift.CallOriginCheck",
    "Lift.CallReturnControl",
    "Lift.CallRunWords",
    "Lift.CallViewTried",
    "Lift.CalldataKeys",
    "Lift.CalldataSelectorWord",
    "Lift.Check",
    "Lift.CheckFast",
    "Lift.ClaimReturn",
    "Lift.ClzStep",
    "Lift.CodeStarts",
    "Lift.CreationCollision",
    "Lift.CreationSettle",
    "Lift.DecoderOps",
    "Lift.DelegateCallBoundary",
    "Lift.DelegateReply",
    "Lift.DispatchEffects",
    "Lift.DispatchKeys",
    "Lift.DispatchSuffix",
    "Lift.Eval",
    "Lift.EvalAxioms",
    "Lift.EvalBack",
    "Lift.EvalBase",
    "Lift.EvalCalls",
    "Lift.EvalCallsForth",
    "Lift.EvalForth",
    "Lift.PlainCall",
    "Lift.EvalPlace",
    "Lift.EvalTold",
    "Lift.FrameBridge",
    "Lift.FreePtr",
    "Lift.FreePtr.BndInterval",
    "Lift.FreePtr.Entered",
    "Lift.FreePtr.Run",
    "Lift.FreePtr.StaticReturnData",
    "Lift.FreePtr.Step",
    "Lift.FreePtrChain",
    "Lift.FreePtrFacts",
    "Lift.FullMathWord",
    "Lift.FuncEq",
    "Lift.GasDelegate",
    "Lift.GasDispatch",
    "Lift.GasReach",
    "Lift.GasWalk",
    "Lift.GasWalkCopy",
    "Lift.GasWalkFinish",
    "Lift.GasWalkPriced",
    "Lift.GasWalkReply",
    "Lift.HeapCells",
    "Lift.LiftControls",
    "Lift.LocalFrameStorage",
    "Lift.LocalWord",
    "Lift.LocatedFinish",
    "Lift.LocatedPrefix",
    "Lift.LocatedReturn",
    "Lift.LocatedWordStore",
    "Lift.LogStep",
    "Lift.McopyStep",
    "Lift.MemFacts",
    "Lift.MemoryCopy",
    "Lift.MemoryWindows",
    "Lift.NextTrace",
    "Lift.NodeKinds",
    "Lift.PackedAddress",
    "Lift.PrecompileCall",
    "Lift.PrecompileCallAxioms",
    "Lift.PrefixExponent",
    "Lift.PrefixShuffle",
    "Lift.Quiet",
    "Lift.QuietCallStorage",
    "Lift.QuietFrameStorage",
    "Lift.ReadOnlyHistory",
    "Lift.ReturnDataStep",
    "Lift.ReturnDataWord",
    "Lift.SelectorMemory",
    "Lift.ShuffleInputs",
    "Lift.SiteIn",
    "Lift.SolcAbiCopy",
    "Lift.SolcAbiCopyAxioms",
    "Lift.SolcCheckedMath",
    "Lift.SolcPush",
    "Lift.SolcRecovery",
    "Lift.SolcStringClear",
    "Lift.SolcStringCopy",
    "Lift.SolcStringDecode",
    "Lift.SolcStringStore",
    "Lift.SolcStringWalk",
    "Lift.SolcStringWords",
    "Lift.Sound",
    "Lift.SpineAll",
    "Lift.SpineArguments",
    "Lift.SpineCall",
    "Lift.SpineContext",
    "Lift.SpineEnds",
    "Lift.SpineFinish",
    "Lift.SpineHashes",
    "Lift.SpineIncoming",
    "Lift.SpineJumpIn",
    "Lift.SpineOps",
    "Lift.SpinePred",
    "Lift.SpinePredTable",
    "Lift.SpinePrefix",
    "Lift.SpinePrefixRun",
    "Lift.SpinePrefixStep",
    "Lift.SpineReturn",
    "Lift.SpineStep",
    "Lift.SpineStorage",
    "Lift.SpineStoreCount",
    "Lift.SpineStoreCountAxioms",
    "Lift.SpineStoreEffects",
    "Lift.SpineStoreWalk",
    "Lift.SpineStraight",
    "Lift.SpineTransient",
    "Lift.StaticCallRoute",
    "Lift.StaticCallStep",
    "Lift.StaticCallStorage",
    "Lift.StaticReadBytes",
    "Lift.StaticReadCert",
    "Lift.StaticReadDelegate",
    "Lift.StaticReadFrame",
    "Lift.StaticReadTree",
    "Lift.StaticStepStorage",
    "Lift.StaticStepTransient",
    "Lift.StepFacts",
    "Lift.StorageQuiet",
    "Lift.Store",
    "Lift.StoreCoverage",
    "Lift.StoreKeys",
    "Lift.StorePath",
    "Lift.StorePrefix",
    "Lift.StorePrefixStack",
    "Lift.StoresFirst",
    "Lift.SymCall",
    "Lift.SymExp",
    "Lift.SymMem",
    "Lift.SymRun",
    "Lift.SymSound",
    "Lift.SymTactic",
    "Lift.Transfer",
    "Lift.WordBits",
    "Lift.WordInputs",
    "Lift.WordSigned",
    "Lift.WordStore",
    "Lift.ZeroResult",
    "NativePilot.Compiler.Blocks",
    "NativePilot.Compiler.Eval",
    "NativePilot.Compiler.EvalBack",
    "NativePilot.Compiler.EvalForth",
    "NativePilot.Compiler.EvalLayout",
    "NativePilot.Compiler.EvalLift",
    "NativePilot.Compiler.EvalTable",
    "NativePilot.Compiler.OptSoundness",
    "NativePilot.Compiler.Optimize",
    "NativePilot.Compiler.Soundness",
    "NativePilot.Compiler.StepKit",
    "NativePilot.Compiler.StepTactic",
    "NativePilot.Compiler.Syntax",
    "ProofRecipeTactic",
    "ProofRecipesGenerated",
    "Tactics",
    "Uniswap.V4.HexJoin",
    "Uniswap.V4.Proof.IntegrityCodeHeldCalls",
    "Uniswap.V4.Proof.SegmentClaimPermissionTransient",
    "Uniswap.V4.Proof.SegmentQuietAccountingSpine",
    "Uniswap.V4.Proof.WordsDistinct",
]

CONTRACTS = {
    "alm-proxy": [
        "Lift.AlmProxy.BundleReply",
        "Lift.AlmProxy.Cert",
        "Lift.AlmProxy.Check",
        "Lift.AlmProxy.CheckBatch0",
        "Lift.AlmProxy.CheckTrie",
        "Lift.AlmProxy.Control",
        "Lift.AlmProxy.CopyLoop",
        "Lift.AlmProxy.Decode",
        "Lift.AlmProxy.Finish",
        "Lift.AlmProxy.Frame",
        "Lift.AlmProxy.Lift",
        "Lift.AlmProxy.LiftAxioms",
        "Lift.AlmProxy.Pack",
        "Lift.AlmProxy.Role",
    ],
    "uniswap-v4-pool-manager": [
        "Uniswap.V4.Proof.F7AssemblyAxioms",
        "Uniswap.V4.Proof.F3SessionReturn",
        "Uniswap.V4.Proof.F3SessionOperation",
        "Uniswap.V4.Proof.F3SessionFunds",
        "Uniswap.V4.Proof.F3SessionCalls",
        "Uniswap.V4.Proof.F3ProtocolSegment",
        "Lift.UniswapV4.PoolManager.UnlockDecoder2",
        "Lift.UniswapV4.PoolManager.UnlockDecoder1",
        "Lift.UniswapV4.PoolManager.UnlockDecoder0",
        "Lift.UniswapV4.PoolManager.UnlockDecoder",
        "Lift.UniswapV4.PoolManager.AccountDeltaCall",
        "Lift.UniswapV4.PoolManager.AccountingRule",
        "Lift.UniswapV4.PoolManager.AfterHookChecks",
        "Lift.UniswapV4.PoolManager.AfterHookPackets",
        "Lift.UniswapV4.PoolManager.AfterLiquidityCopy",
        "Lift.UniswapV4.PoolManager.AfterLiquidityGuardChecks",
        "Lift.UniswapV4.PoolManager.AfterLiquidityHeader",
        "Lift.UniswapV4.PoolManager.AfterLiquidityHookPacket",
        "Lift.UniswapV4.PoolManager.AfterLiquidityTarget",
        "Lift.UniswapV4.PoolManager.AfterSwapCopyFields",
        "Lift.UniswapV4.PoolManager.AfterSwapCopyTail",
        "Lift.UniswapV4.PoolManager.AfterSwapHeader",
        "Lift.UniswapV4.PoolManager.AfterSwapHookPacket",
        "Lift.UniswapV4.PoolManager.AfterSwapTarget",
        "Lift.UniswapV4.PoolManager.BeforeLiquidityCopy",
        "Lift.UniswapV4.PoolManager.BeforeLiquidityDonateFinalizer",
        "Lift.UniswapV4.PoolManager.BeforeLiquidityGuard",
        "Lift.UniswapV4.PoolManager.BeforeLiquidityHeader",
        "Lift.UniswapV4.PoolManager.BeforeLiquidityHookPacket",
        "Lift.UniswapV4.PoolManager.BeforeLiquidityKey",
        "Lift.UniswapV4.PoolManager.BeforeLiquidityRemoveGuard",
        "Lift.UniswapV4.PoolManager.BeforeSwapAllocatorIn",
        "Lift.UniswapV4.PoolManager.BeforeSwapAllocatorIn0",
        "Lift.UniswapV4.PoolManager.BeforeSwapAllocatorIn1",
        "Lift.UniswapV4.PoolManager.BeforeSwapAllocatorIn2",
        "Lift.UniswapV4.PoolManager.BeforeSwapAllocatorIn3",
        "Lift.UniswapV4.PoolManager.BeforeSwapAllocatorWrite",
        "Lift.UniswapV4.PoolManager.BeforeSwapCopyCheck",
        "Lift.UniswapV4.PoolManager.BeforeSwapEncoderCall",
        "Lift.UniswapV4.PoolManager.BeforeSwapEncoderReturn",
        "Lift.UniswapV4.PoolManager.BeforeSwapHeader",
        "Lift.UniswapV4.PoolManager.BeforeSwapHeaderEffects",
        "Lift.UniswapV4.PoolManager.BeforeSwapHookPacket",
        "Lift.UniswapV4.PoolManager.BeforeSwapParams",
        "Lift.UniswapV4.PoolManager.BeforeSwapTarget",
        "Lift.UniswapV4.PoolManager.BytesEncoderReturn",
        "Lift.UniswapV4.PoolManager.CallClassified",
        "Lift.UniswapV4.PoolManager.CallSites",
        "Lift.UniswapV4.PoolManager.CallbackSite",
        "Lift.UniswapV4.PoolManager.CallerPostAnchor",
        "Lift.UniswapV4.PoolManager.CallerPostPc",
        "Lift.UniswapV4.PoolManager.Cert",
        "Lift.UniswapV4.PoolManager.Check",
        "Lift.UniswapV4.PoolManager.CheckBatch0",
        "Lift.UniswapV4.PoolManager.CheckBatch1",
        "Lift.UniswapV4.PoolManager.CheckBatch10",
        "Lift.UniswapV4.PoolManager.CheckBatch11",
        "Lift.UniswapV4.PoolManager.CheckBatch2",
        "Lift.UniswapV4.PoolManager.CheckBatch3",
        "Lift.UniswapV4.PoolManager.CheckBatch4",
        "Lift.UniswapV4.PoolManager.CheckBatch5",
        "Lift.UniswapV4.PoolManager.CheckBatch6",
        "Lift.UniswapV4.PoolManager.CheckBatch7",
        "Lift.UniswapV4.PoolManager.CheckBatch8",
        "Lift.UniswapV4.PoolManager.CheckBatch9",
        "Lift.UniswapV4.PoolManager.CheckTrie",
        "Lift.UniswapV4.PoolManager.ClaimMintBurnBody",
        "Lift.UniswapV4.PoolManager.ClaimMintBurnSpine",
        "Lift.UniswapV4.PoolManager.ClaimPermissionApprove",
        "Lift.UniswapV4.PoolManager.ClaimPermissionDecode",
        "Lift.UniswapV4.PoolManager.ClaimPermissionDispatch",
        "Lift.UniswapV4.PoolManager.ClaimPermissionHash",
        "Lift.UniswapV4.PoolManager.ClaimPermissionOperator",
        "Lift.UniswapV4.PoolManager.ClaimTransferBody",
        "Lift.UniswapV4.PoolManager.ClaimTransferMath",
        "Lift.UniswapV4.PoolManager.ClaimTransferSpine",
        "Lift.UniswapV4.PoolManager.ClaimTransferStores",
        "Lift.UniswapV4.PoolManager.ClearBody",
        "Lift.UniswapV4.PoolManager.ClearDelta",
        "Lift.UniswapV4.PoolManager.ClearDispatchSpine",
        "Lift.UniswapV4.PoolManager.ClearSpine",
        "Lift.UniswapV4.PoolManager.ClearSpineTail",
        "Lift.UniswapV4.PoolManager.CodeBridge",
        "Lift.UniswapV4.PoolManager.CollectFeesSpine",
        "Lift.UniswapV4.PoolManager.ConfigSpine",
        "Lift.UniswapV4.PoolManager.ConfigStore",
        "Lift.UniswapV4.PoolManager.DirectHookGuardChecks",
        "Lift.UniswapV4.PoolManager.DispatchCoverage",
        "Lift.UniswapV4.PoolManager.DispatchEntry",
        "Lift.UniswapV4.PoolManager.DispatchPrefix",
        "Lift.UniswapV4.PoolManager.DispatchSpine",
        "Lift.UniswapV4.PoolManager.DonateBodyGrowth",
        "Lift.UniswapV4.PoolManager.DonateEntry",
        "Lift.UniswapV4.PoolManager.DonateHookCopy",
        "Lift.UniswapV4.PoolManager.DonateHookHeader",
        "Lift.UniswapV4.PoolManager.DonateHookKey",
        "Lift.UniswapV4.PoolManager.DonateHookPacket",
        "Lift.UniswapV4.PoolManager.DonateHookSite",
        "Lift.UniswapV4.PoolManager.DonateHookTarget",
        "Lift.UniswapV4.PoolManager.DonateMath",
        "Lift.UniswapV4.PoolManager.DonateSpine",
        "Lift.UniswapV4.PoolManager.ExtsloadReply",
        "Lift.UniswapV4.PoolManager.ExttloadReply",
        "Lift.UniswapV4.PoolManager.ExttloadReplyAxioms",
        "Lift.UniswapV4.PoolManager.FeeBoundaryCode",
        "Lift.UniswapV4.PoolManager.FeeConfigSpine",
        "Lift.UniswapV4.PoolManager.FeeSwapKeyFacts",
        "Lift.UniswapV4.PoolManager.FeeWalkFacts",
        "Lift.UniswapV4.PoolManager.GasModifyHead",
        "Lift.UniswapV4.PoolManager.GasModifyHeadA",
        "Lift.UniswapV4.PoolManager.GasModifyHeadB",
        "Lift.UniswapV4.PoolManager.GasModifyHeadC",
        "Lift.UniswapV4.PoolManager.GasModifyKit",
        "Lift.UniswapV4.PoolManager.GasModifyTicks",
        "Lift.UniswapV4.PoolManager.GasModifyTicksA",
        "Lift.UniswapV4.PoolManager.GasModifyTicksB",
        "Lift.UniswapV4.PoolManager.GasModifyTicksKit",
        "Lift.UniswapV4.PoolManager.GasPricedAxioms",
        "Lift.UniswapV4.PoolManager.GasPricedCharges",
        "Lift.UniswapV4.PoolManager.GasPricedStoreDemo",
        "Lift.UniswapV4.PoolManager.GasPricedTicks",
        "Lift.UniswapV4.PoolManager.GasUnlock",
        "Lift.UniswapV4.PoolManager.HookAllocation",
        "Lift.UniswapV4.PoolManager.HookBoundarySlice",
        "Lift.UniswapV4.PoolManager.HookCallIn",
        "Lift.UniswapV4.PoolManager.HookCallIn0",
        "Lift.UniswapV4.PoolManager.HookCallIn1",
        "Lift.UniswapV4.PoolManager.HookCallIn2",
        "Lift.UniswapV4.PoolManager.HookCallIn3",
        "Lift.UniswapV4.PoolManager.HookCallOrigin",
        "Lift.UniswapV4.PoolManager.HookCallSite",
        "Lift.UniswapV4.PoolManager.HookFreePtr",
        "Lift.UniswapV4.PoolManager.HookFreePtrData0",
        "Lift.UniswapV4.PoolManager.HookFreePtrData1",
        "Lift.UniswapV4.PoolManager.HookFreePtrData2",
        "Lift.UniswapV4.PoolManager.HookFreePtrData3",
        "Lift.UniswapV4.PoolManager.HookFreePtrStep",
        "Lift.UniswapV4.PoolManager.HookKeyEncode",
        "Lift.UniswapV4.PoolManager.HookOriginIn",
        "Lift.UniswapV4.PoolManager.HookOriginIn0",
        "Lift.UniswapV4.PoolManager.HookOriginIn1",
        "Lift.UniswapV4.PoolManager.HookOriginIn2",
        "Lift.UniswapV4.PoolManager.HookOriginIn3",
        "Lift.UniswapV4.PoolManager.HookPacketFinalizer",
        "Lift.UniswapV4.PoolManager.HookPacketOrigin",
        "Lift.UniswapV4.PoolManager.HookPacketOrigin0",
        "Lift.UniswapV4.PoolManager.HookPacketOrigin1",
        "Lift.UniswapV4.PoolManager.HookPacketOrigin2",
        "Lift.UniswapV4.PoolManager.HookPacketOrigin3",
        "Lift.UniswapV4.PoolManager.HookPacketRead",
        "Lift.UniswapV4.PoolManager.HookPacketReadSteps",
        "Lift.UniswapV4.PoolManager.HookPacketRuns",
        "Lift.UniswapV4.PoolManager.HookPacketTrace",
        "Lift.UniswapV4.PoolManager.HookPackets",
        "Lift.UniswapV4.PoolManager.InitHookAssembly",
        "Lift.UniswapV4.PoolManager.InitHookChecks",
        "Lift.UniswapV4.PoolManager.InitHookHeaders",
        "Lift.UniswapV4.PoolManager.InitHookPackets",
        "Lift.UniswapV4.PoolManager.InitHookTailFields",
        "Lift.UniswapV4.PoolManager.InitHookTails",
        "Lift.UniswapV4.PoolManager.InitHookTargets",
        "Lift.UniswapV4.PoolManager.InitializeSpine",
        "Lift.UniswapV4.PoolManager.KeyAnn.CheckLock",
        "Lift.UniswapV4.PoolManager.KeyAnn.CheckManager",
        "Lift.UniswapV4.PoolManager.KeyAnn.CheckPool",
        "Lift.UniswapV4.PoolManager.KeyWidth",
        "Lift.UniswapV4.PoolManager.Layout",
        "Lift.UniswapV4.PoolManager.LayoutBridge",
        "Lift.UniswapV4.PoolManager.LayoutBridgeSlices",
        "Lift.UniswapV4.PoolManager.Lift",
        "Lift.UniswapV4.PoolManager.LiquidityAfterPacket",
        "Lift.UniswapV4.PoolManager.LockFlag",
        "Lift.UniswapV4.PoolManager.ManagerKeys",
        "Lift.UniswapV4.PoolManager.ManagerOps",
        "Lift.UniswapV4.PoolManager.ManagerRecordKeys",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityAfterFinish",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityAfterHook",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityAfterHookAxioms",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityAmounts",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityClear",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityDelta",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityEntry",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityFees",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityFinish",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityHook",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityInside",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityJoin",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityJoinQuiet",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityModel",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityPosition",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityPrincipal",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityReturn",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityStoreCount",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityTail",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityTicks",
        "Lift.UniswapV4.PoolManager.ModifyLiquidityUpper",
        "Lift.UniswapV4.PoolManager.MulticallSelector",
        "Lift.UniswapV4.PoolManager.PacketAllocatorWalk",
        "Lift.UniswapV4.PoolManager.PacketFinalizerWalk",
        "Lift.UniswapV4.PoolManager.PoolStoreKeys",
        "Lift.UniswapV4.PoolManager.PositionWriteSlice",
        "Lift.UniswapV4.PoolManager.PositionWriteSliceH",
        "Lift.UniswapV4.PoolManager.SelfTransferSelector",
        "Lift.UniswapV4.PoolManager.SettleEntry",
        "Lift.UniswapV4.PoolManager.SettleFunding",
        "Lift.UniswapV4.PoolManager.SettlePosting",
        "Lift.UniswapV4.PoolManager.SwapAfterCallback",
        "Lift.UniswapV4.PoolManager.SwapAfterDispatch",
        "Lift.UniswapV4.PoolManager.SwapAfterEvent",
        "Lift.UniswapV4.PoolManager.SwapAfterHook",
        "Lift.UniswapV4.PoolManager.SwapAfterPacket",
        "Lift.UniswapV4.PoolManager.SwapBeforeHook",
        "Lift.UniswapV4.PoolManager.SwapBitmap",
        "Lift.UniswapV4.PoolManager.SwapBitmapTrace",
        "Lift.UniswapV4.PoolManager.SwapBitmapWords",
        "Lift.UniswapV4.PoolManager.SwapCallees",
        "Lift.UniswapV4.PoolManager.SwapCore",
        "Lift.UniswapV4.PoolManager.SwapCrossTrace",
        "Lift.UniswapV4.PoolManager.SwapEntry",
        "Lift.UniswapV4.PoolManager.SwapEntryGuards",
        "Lift.UniswapV4.PoolManager.SwapEntrySlice",
        "Lift.UniswapV4.PoolManager.SwapEntryState",
        "Lift.UniswapV4.PoolManager.SwapExit",
        "Lift.UniswapV4.PoolManager.SwapFullMath",
        "Lift.UniswapV4.PoolManager.SwapHookCall",
        "Lift.UniswapV4.PoolManager.SwapHookPacket",
        "Lift.UniswapV4.PoolManager.SwapHookReply",
        "Lift.UniswapV4.PoolManager.SwapHookUpdate",
        "Lift.UniswapV4.PoolManager.SwapInputKey",
        "Lift.UniswapV4.PoolManager.SwapInputParams",
        "Lift.UniswapV4.PoolManager.SwapInputPool",
        "Lift.UniswapV4.PoolManager.SwapIter",
        "Lift.UniswapV4.PoolManager.SwapIterAmounts",
        "Lift.UniswapV4.PoolManager.SwapIterCallees",
        "Lift.UniswapV4.PoolManager.SwapIterCross",
        "Lift.UniswapV4.PoolManager.SwapIterFees",
        "Lift.UniswapV4.PoolManager.SwapIterHead",
        "Lift.UniswapV4.PoolManager.SwapIterKit",
        "Lift.UniswapV4.PoolManager.SwapIterMem",
        "Lift.UniswapV4.PoolManager.SwapIterRel",
        "Lift.UniswapV4.PoolManager.SwapIterRules",
        "Lift.UniswapV4.PoolManager.SwapIterStepIn",
        "Lift.UniswapV4.PoolManager.SwapIterStepOut",
        "Lift.UniswapV4.PoolManager.SwapKeyAnn",
        "Lift.UniswapV4.PoolManager.SwapKeyHashed",
        "Lift.UniswapV4.PoolManager.SwapKeyProvenance",
        "Lift.UniswapV4.PoolManager.SwapLoop",
        "Lift.UniswapV4.PoolManager.SwapLoopRun",
        "Lift.UniswapV4.PoolManager.SwapOuterParams",
        "Lift.UniswapV4.PoolManager.SwapPacketCopy",
        "Lift.UniswapV4.PoolManager.SwapPoolTrace",
        "Lift.UniswapV4.PoolManager.SwapProtocolCredit",
        "Lift.UniswapV4.PoolManager.SwapReadsCongr",
        "Lift.UniswapV4.PoolManager.SwapSqrtPriceMath",
        "Lift.UniswapV4.PoolManager.SwapStoreOrigin",
        "Lift.UniswapV4.PoolManager.SwapStoreSlots",
        "Lift.UniswapV4.PoolManager.SwapStores",
        "Lift.UniswapV4.PoolManager.SwapStoresFirst",
        "Lift.UniswapV4.PoolManager.SwapTailPosting",
        "Lift.UniswapV4.PoolManager.SwapTailStorage",
        "Lift.UniswapV4.PoolManager.SwapTickAtPrice",
        "Lift.UniswapV4.PoolManager.SwapTickMath",
        "Lift.UniswapV4.PoolManager.SwapWorldKit",
        "Lift.UniswapV4.PoolManager.SyncBalanceQuery",
        "Lift.UniswapV4.PoolManager.SyncSettleSlice",
        "Lift.UniswapV4.PoolManager.SyncSpine",
        "Lift.UniswapV4.PoolManager.TakeEntry",
        "Lift.UniswapV4.PoolManager.TransferBranchIn",
        "Lift.UniswapV4.PoolManager.TransferBranchIn0",
        "Lift.UniswapV4.PoolManager.TransferBranchIn1",
        "Lift.UniswapV4.PoolManager.TransferBranchIn2",
        "Lift.UniswapV4.PoolManager.TransferBranchIn3",
        "Lift.UniswapV4.PoolManager.TransferSite",
        "Lift.UniswapV4.PoolManager.UnknownSelectorQuiet",
        "Lift.UniswapV4.PoolManager.UnlockEntry",
        "Lift.UniswapV4.PoolManager.UnlockFlag",
        "Lift.UniswapV4.PoolManager.UnlockIn",
        "Lift.UniswapV4.PoolManager.UnlockIn0",
        "Lift.UniswapV4.PoolManager.UnlockIn1",
        "Lift.UniswapV4.PoolManager.UnlockIn2",
        "Lift.UniswapV4.PoolManager.UnlockIn3",
        "Lift.UniswapV4.PoolManager.UnlockReturn",
        "Lift.UniswapV4.PoolManager.UnlockSelector",
        "Lift.UniswapV4.PoolManager.UnlockSite",
        "Lift.UniswapV4.PoolManager.UnlockWalk",
        "Lift.UniswapV4.PoolManager.WalkCore",
        "Lift.UniswapV4.PoolManager.WalkFacts",
        "Lift.UniswapV4.PoolManagerCreation.Cert",
        "Lift.UniswapV4.PoolManagerCreation.Check",
        "Lift.UniswapV4.PoolManagerCreation.CheckTrie",
        "Lift.UniswapV4.PoolManagerCreation.Code",
        "Lift.UniswapV4.PoolManagerCreation.Lift",
        "Lift.UniswapV4.TickWord",
        "Uniswap.V4.Checks",
        "Uniswap.V4.Code",
        "Uniswap.V4.CodeLines",
        "Uniswap.V4.Creation",
        "Uniswap.V4.CreationCode",
        "Uniswap.V4.CreationCodeEq",
        "Uniswap.V4.CreationWalk",
        "Uniswap.V4.Exec.Cases",
        "Uniswap.V4.Exec.CasesDust",
        "Uniswap.V4.Exec.CasesExtreme",
        "Uniswap.V4.Exec.Claims",
        "Uniswap.V4.Exec.Controls",
        "Uniswap.V4.Exec.Harness",
        "Uniswap.V4.Exec.Hook",
        "Uniswap.V4.Exec.HookCases",
        "Uniswap.V4.Exec.HookFail",
        "Uniswap.V4.Exec.HookLockstep",
        "Uniswap.V4.Exec.Lockstep",
        "Uniswap.V4.Exec.Reverts",
        "Uniswap.V4.Exec.RouterTest",
        "Uniswap.V4.Exec.Session1",
        "Uniswap.V4.Exec.WitnessChecks",
        "Uniswap.V4.Exec.WitnessData",
        "Uniswap.V4.Exec.WitnessFees",
        "Uniswap.V4.Exec.WitnessHistory",
        "Uniswap.V4.Exec.WitnessKit",
        "Uniswap.V4.FeeAccrual",
        "Uniswap.V4.Headline.FeeAccrual",
        "Uniswap.V4.Headline.FeesOwed",
        "Uniswap.V4.Headline.Solvency",
        "Uniswap.V4.Headline.SolvencyByRules",
        "Uniswap.V4.Headline.SolvencyChecks",
        "Uniswap.V4.Headline.SurfaceCheck",
        "Uniswap.V4.History",
        "Uniswap.V4.Instance",
        "Uniswap.V4.Layout",
        "Uniswap.V4.Ledger",
        "Uniswap.V4.LiquidityCall",
        "Uniswap.V4.Proof.BeforeSelFacts",
        "Uniswap.V4.Proof.Book",
        "Uniswap.V4.Proof.BookFacts",
        "Uniswap.V4.Proof.ClaimMintBurnBook",
        "Uniswap.V4.Proof.ClaimMintBurnSegment",
        "Uniswap.V4.Proof.ClaimPermissionAccounting",
        "Uniswap.V4.Proof.ClaimPermissionSeparation",
        "Uniswap.V4.Proof.ClaimPermissionSlot",
        "Uniswap.V4.Proof.ClaimTransferBook",
        "Uniswap.V4.Proof.DeltaPosting",
        "Uniswap.V4.Proof.DonateReadback",
        "Uniswap.V4.Proof.EtherNextHistory",
        "Uniswap.V4.Proof.EtherNextInner",
        "Uniswap.V4.Proof.EtherNextOuter",
        "Uniswap.V4.Proof.EtherNextRoot",
        "Uniswap.V4.Proof.F2Between",
        "Uniswap.V4.Proof.F2BetweenAxioms",
        "Uniswap.V4.Proof.F2Integrity",
        "Uniswap.V4.Proof.F3AtCalls",
        "Uniswap.V4.Proof.F3AtCallsAxioms",
        "Uniswap.V4.Proof.F3PostingIdentity",
        "Uniswap.V4.Proof.F3PostingIdentityAxioms",
        "Uniswap.V4.Proof.F3Protocol",
        "Uniswap.V4.Proof.F3ProtocolAxioms",
        "Uniswap.V4.Proof.F7Assembly",
        "Uniswap.V4.Proof.F7BeforeHook",
        "Uniswap.V4.Proof.F7CallerPost",
        "Uniswap.V4.Proof.F7CallerPosting",
        "Uniswap.V4.Proof.F7ExactStatement",
        "Uniswap.V4.Proof.F7HookPosting",
        "Uniswap.V4.Proof.F7JoinReaders",
        "Uniswap.V4.Proof.F7Places",
        "Uniswap.V4.Proof.F7ReplyNoShare",
        "Uniswap.V4.Proof.F7ReplyNoShareAxioms",
        "Uniswap.V4.Proof.F7SkipBefore",
        "Uniswap.V4.Proof.F7SkipCore",
        "Uniswap.V4.Proof.FeeAccrual",
        "Uniswap.V4.Proof.FeeAccrualCallBooks",
        "Uniswap.V4.Proof.FeeAccrualFacts",
        "Uniswap.V4.Proof.FeeAccrualHistory",
        "Uniswap.V4.Proof.FeeAccrualHistoryFacts",
        "Uniswap.V4.Proof.FeeAccrualProof",
        "Uniswap.V4.Proof.FeeAccrualWalks",
        "Uniswap.V4.Proof.FeeBoundary",
        "Uniswap.V4.Proof.FeeBoundaryClass",
        "Uniswap.V4.Proof.FeeCallbackLocation",
        "Uniswap.V4.Proof.FeeCallbackLocationSpine",
        "Uniswap.V4.Proof.FeeCallbackLocationUpdate",
        "Uniswap.V4.Proof.FeeCreditCorrespondence",
        "Uniswap.V4.Proof.FeeCreditSegment",
        "Uniswap.V4.Proof.FeeHopClass",
        "Uniswap.V4.Proof.FeeHopClassAlignment",
        "Uniswap.V4.Proof.FeeHopClassComposition",
        "Uniswap.V4.Proof.FeeHopClassOwnership",
        "Uniswap.V4.Proof.FeeHopClassPath",
        "Uniswap.V4.Proof.FeeHopClassSegment",
        "Uniswap.V4.Proof.FeeHopReduction",
        "Uniswap.V4.Proof.FeesAccrueUndisturbed",
        "Uniswap.V4.Proof.FeesAccrueUndisturbedClosed",
        "Uniswap.V4.Proof.FeesOwedBridgesAxioms",
        "Uniswap.V4.Proof.FeesOwedChainAxioms",
        "Uniswap.V4.Proof.FeesOwedHelpers",
        "Uniswap.V4.Proof.FeesOwedMoments",
        "Uniswap.V4.Proof.FeesOwedProof",
        "Uniswap.V4.Proof.FeesOwedReadsPool",
        "Uniswap.V4.Proof.FeesOwedSnapshot",
        "Uniswap.V4.Proof.GrowthFrame",
        "Uniswap.V4.Proof.GrowthFrameClaims",
        "Uniswap.V4.Proof.GrowthFrameModify",
        "Uniswap.V4.Proof.GrowthFramePool",
        "Uniswap.V4.Proof.GrowthFrameQuiet",
        "Uniswap.V4.Proof.GrowthFrameSwap",
        "Uniswap.V4.Proof.GrowthFrameWords",
        "Uniswap.V4.Proof.HeadlineAxioms",
        "Uniswap.V4.Proof.HistoricalBurnRead",
        "Uniswap.V4.Proof.HistoricalBurnReadAxioms",
        "Uniswap.V4.Proof.HistoricalBurnStatic",
        "Uniswap.V4.Proof.HistoryCallsKeepUnlocked",
        "Uniswap.V4.Proof.HistoryKeepsPrice",
        "Uniswap.V4.Proof.Interface",
        "Uniswap.V4.Proof.LiquidityPostings",
        "Uniswap.V4.Proof.ManagerCalls",
        "Uniswap.V4.Proof.ManagerRejectsValidation",
        "Uniswap.V4.Proof.ManagerRejectsValidationAxioms",
        "Uniswap.V4.Proof.ModifyLiquidityCharge",
        "Uniswap.V4.Proof.ModifyLiquidityGhost",
        "Uniswap.V4.Proof.ModifyLiquidityGross",
        "Uniswap.V4.Proof.ModifyLiquidityJoinRel",
        "Uniswap.V4.Proof.ModifyLiquidityPositionRefine",
        "Uniswap.V4.Proof.ModifyLiquidityRefines",
        "Uniswap.V4.Proof.ModifyLiquiditySlots",
        "Uniswap.V4.Proof.ModifyLiquidityTailRefine",
        "Uniswap.V4.Proof.ModifyLiquidityTickWrites",
        "Uniswap.V4.Proof.ModifyLiquidityTicksRefine",
        "Uniswap.V4.Proof.ModifyLiquidityZeroNonempty",
        "Uniswap.V4.Proof.ModifyLiquidityZeroNonemptyAxioms",
        "Uniswap.V4.Proof.NextWorldsHistory",
        "Uniswap.V4.Proof.NextWorldsOuter",
        "Uniswap.V4.Proof.NextWorldsOuterRoot",
        "Uniswap.V4.Proof.NextWorldsReturn",
        "Uniswap.V4.Proof.NoRootCaller",
        "Uniswap.V4.Proof.OpsOfMem",
        "Uniswap.V4.Proof.OpsOfMemAxioms",
        "Uniswap.V4.Proof.OuterReturnLock",
        "Uniswap.V4.Proof.OuterReturnLockCallSites",
        "Uniswap.V4.Proof.OuterReturnLockCaller",
        "Uniswap.V4.Proof.OuterReturnLockCalls",
        "Uniswap.V4.Proof.OuterReturnLockFinish",
        "Uniswap.V4.Proof.OuterReturnLockRoot",
        "Uniswap.V4.Proof.OwedCodeHistory",
        "Uniswap.V4.Proof.OwedCodeRoot",
        "Uniswap.V4.Proof.OwedCreator",
        "Uniswap.V4.Proof.OwedEncoding",
        "Uniswap.V4.Proof.OwedFrames",
        "Uniswap.V4.Proof.OwedSizes",
        "Uniswap.V4.Proof.OwedStatic",
        "Uniswap.V4.Proof.OwedUpdatePrefix",
        "Uniswap.V4.Proof.PoolSlotsApart",
        "Uniswap.V4.Proof.PositionCallWords",
        "Uniswap.V4.Proof.PostingChain",
        "Uniswap.V4.Proof.PriorStartsWalk",
        "Uniswap.V4.Proof.Root",
        "Uniswap.V4.Proof.RuleBookExecution",
        "Uniswap.V4.Proof.SegmentAssembly",
        "Uniswap.V4.Proof.SegmentAssemblyPending",
        "Uniswap.V4.Proof.SegmentAssemblyScan",
        "Uniswap.V4.Proof.SegmentAssemblyValue",
        "Uniswap.V4.Proof.SegmentCallPrefix",
        "Uniswap.V4.Proof.SegmentClaimPermission",
        "Uniswap.V4.Proof.SegmentClaimTransfer",
        "Uniswap.V4.Proof.SegmentClear",
        "Uniswap.V4.Proof.SegmentClearDeployed",
        "Uniswap.V4.Proof.SegmentCollectProtocolFees",
        "Uniswap.V4.Proof.SegmentConfig",
        "Uniswap.V4.Proof.SegmentCover",
        "Uniswap.V4.Proof.SegmentDispatch",
        "Uniswap.V4.Proof.SegmentDonate",
        "Uniswap.V4.Proof.SegmentEndFacts",
        "Uniswap.V4.Proof.SegmentFeeConfig",
        "Uniswap.V4.Proof.SegmentGetterGroup",
        "Uniswap.V4.Proof.SegmentGetterGroupCheck",
        "Uniswap.V4.Proof.SegmentGetterGroupWorld",
        "Uniswap.V4.Proof.SegmentInitialize",
        "Uniswap.V4.Proof.SegmentLink",
        "Uniswap.V4.Proof.SegmentLocks",
        "Uniswap.V4.Proof.SegmentLocksEntry",
        "Uniswap.V4.Proof.SegmentLocksHistory",
        "Uniswap.V4.Proof.SegmentLocksScan",
        "Uniswap.V4.Proof.SegmentLocksStep",
        "Uniswap.V4.Proof.SegmentModifyLiquidity",
        "Uniswap.V4.Proof.SegmentModifyLiquidityResume",
        "Uniswap.V4.Proof.SegmentParseInput",
        "Uniswap.V4.Proof.SegmentParseInputClaim",
        "Uniswap.V4.Proof.SegmentPlainStorage",
        "Uniswap.V4.Proof.SegmentPriorHashes",
        "Uniswap.V4.Proof.SegmentPriorHashesSwap",
        "Uniswap.V4.Proof.SegmentQuietAccounting",
        "Uniswap.V4.Proof.SegmentQuietAccountingGetter",
        "Uniswap.V4.Proof.SegmentQuietAccountingGetterRule",
        "Uniswap.V4.Proof.SegmentSettleCredit",
        "Uniswap.V4.Proof.SegmentStart",
        "Uniswap.V4.Proof.SegmentStretch",
        "Uniswap.V4.Proof.SegmentSwap",
        "Uniswap.V4.Proof.SegmentSwapAssembly",
        "Uniswap.V4.Proof.SegmentSwapRules",
        "Uniswap.V4.Proof.SegmentSync",
        "Uniswap.V4.Proof.SegmentSyncDeployed",
        "Uniswap.V4.Proof.SegmentSyncToken",
        "Uniswap.V4.Proof.SegmentTake",
        "Uniswap.V4.Proof.SegmentUnlock",
        "Uniswap.V4.Proof.SelfTransferQuiet",
        "Uniswap.V4.Proof.SessionPostings",
        "Uniswap.V4.Proof.Solvency",
        "Uniswap.V4.Proof.SolvencyBook",
        "Uniswap.V4.Proof.SolvencyByRulesCallProof",
        "Uniswap.V4.Proof.SolvencyCallCore",
        "Uniswap.V4.Proof.SolvencyDrop",
        "Uniswap.V4.Proof.SolvencyEtherProof",
        "Uniswap.V4.Proof.SolvencyInProgress",
        "Uniswap.V4.Proof.SolvencyInProgressAxioms",
        "Uniswap.V4.Proof.SolvencyInProgressCall",
        "Uniswap.V4.Proof.SolvencyInterface",
        "Uniswap.V4.Proof.SolvencyLocalWithin",
        "Uniswap.V4.Proof.SolvencyLocalWithinAxioms",
        "Uniswap.V4.Proof.SolvencyMidSession",
        "Uniswap.V4.Proof.SolvencyNodes",
        "Uniswap.V4.Proof.SolvencySegmentCore",
        "Uniswap.V4.Proof.SolvencySegmentUndo",
        "Uniswap.V4.Proof.SolvencyShared",
        "Uniswap.V4.Proof.SolvencyStatements",
        "Uniswap.V4.Proof.SolvencyStep",
        "Uniswap.V4.Proof.SolvencyStepAssembly",
        "Uniswap.V4.Proof.SolvencyStepNext",
        "Uniswap.V4.Proof.SolvencyStepOther",
        "Uniswap.V4.Proof.SolvencyTokenProof",
        "Uniswap.V4.Proof.SolvencyTransport",
        "Uniswap.V4.Proof.SolvencyUndo",
        "Uniswap.V4.Proof.SolvencyWalks",
        "Uniswap.V4.Proof.SolventByRules",
        "Uniswap.V4.Proof.StoreOrigin",
        "Uniswap.V4.Proof.SwapDeltaParts",
        "Uniswap.V4.Proof.SwapEndpoint",
        "Uniswap.V4.Proof.SwapFrame",
        "Uniswap.V4.Proof.SwapFromEntry",
        "Uniswap.V4.Proof.SwapGhost",
        "Uniswap.V4.Proof.TakeFunds",
        "Uniswap.V4.Proof.TakeFundsAxioms",
        "Uniswap.V4.Proof.V4Headlines",
        "Uniswap.V4.Proof.WithdrawalBooks",
        "Uniswap.V4.RuleBook",
        "Uniswap.V4.RuleBookCalls",
        "Uniswap.V4.RuleBookProof",
        "Uniswap.V4.RuleBookScan",
        "Uniswap.V4.RuleBookWitness",
        "Uniswap.V4.Solvency",
        "Uniswap.V4.Witness",
    ],
    "uniswap-v4-position-manager": [
        "Lift.UniswapV4.PositionManager.ApprovalSites",
        "Lift.UniswapV4.PositionManager.CallSites",
        "Lift.UniswapV4.PositionManager.Cert",
        "Lift.UniswapV4.PositionManager.Check",
        "Lift.UniswapV4.PositionManager.CheckBatch0",
        "Lift.UniswapV4.PositionManager.CheckBatch1",
        "Lift.UniswapV4.PositionManager.CheckBatch2",
        "Lift.UniswapV4.PositionManager.CheckBatch3",
        "Lift.UniswapV4.PositionManager.CheckBatch4",
        "Lift.UniswapV4.PositionManager.CheckTrie",
        "Lift.UniswapV4.PositionManager.DelegateOperand",
        "Lift.UniswapV4.PositionManager.DelegateSite",
        "Lift.UniswapV4.PositionManager.EndsTree",
        "Lift.UniswapV4.PositionManager.ExternalViewSites",
        "Lift.UniswapV4.PositionManager.FallbackDispatch",
        "Lift.UniswapV4.PositionManager.GasCallback",
        "Lift.UniswapV4.PositionManager.GasCallbackBranch",
        "Lift.UniswapV4.PositionManager.GasCallbackHeadA",
        "Lift.UniswapV4.PositionManager.GasCallbackHeadB",
        "Lift.UniswapV4.PositionManager.GasCallbackKit",
        "Lift.UniswapV4.PositionManager.GasCallbackTailA",
        "Lift.UniswapV4.PositionManager.GasCallbackTailB",
        "Lift.UniswapV4.PositionManager.GasEntry",
        "Lift.UniswapV4.PositionManager.GasMulticallBlocksA",
        "Lift.UniswapV4.PositionManager.GasMulticallBlocksB",
        "Lift.UniswapV4.PositionManager.GasMulticallKit",
        "Lift.UniswapV4.PositionManager.GasToCall",
        "Lift.UniswapV4.PositionManager.GasUnsubscribeBlocks",
        "Lift.UniswapV4.PositionManager.GasUnsubscribeKit",
        "Lift.UniswapV4.PositionManager.HandlerLockSites",
        "Lift.UniswapV4.PositionManager.InitializeCensus",
        "Lift.UniswapV4.PositionManager.InitializeJump",
        "Lift.UniswapV4.PositionManager.InitializeSelector",
        "Lift.UniswapV4.PositionManager.InitializeSteps",
        "Lift.UniswapV4.PositionManager.Lift",
        "Lift.UniswapV4.PositionManager.ModifyNoStore",
        "Lift.UniswapV4.PositionManager.ModifyStoreFree",
        "Lift.UniswapV4.PositionManager.MulticallSites",
        "Lift.UniswapV4.PositionManager.Permit2Anchor",
        "Lift.UniswapV4.PositionManager.Permit2Census",
        "Lift.UniswapV4.PositionManager.Permit2Chains",
        "Lift.UniswapV4.PositionManager.Permit2Incoming",
        "Lift.UniswapV4.PositionManager.Permit2Tables",
        "Lift.UniswapV4.PositionManager.Permit2Target",
        "Lift.UniswapV4.PositionManager.PermitSites",
        "Lift.UniswapV4.PositionManager.PositionLiquidityJump",
        "Lift.UniswapV4.PositionManager.PositionLiquidityPacket",
        "Lift.UniswapV4.PositionManager.ResidualEntrySites",
        "Lift.UniswapV4.PositionManager.ShellMasks",
        "Lift.UniswapV4.PositionManager.ShellReads",
        "Lift.UniswapV4.PositionManager.ShellSites",
        "Lift.UniswapV4.PositionManager.SubscribeKit",
        "Lift.UniswapV4.PositionManager.SubscribeSites",
        "Lift.UniswapV4.PositionManager.TokenURISite",
        "Lift.UniswapV4.PositionManager.ViewSites",
    ],
    "uniswap-v4-usdc": [
        "Lift.FreePtr.Usdc.UpgraderV2.Ann",
        "Lift.FreePtr.Usdc.UpgraderV2.Check",
        "Lift.FreePtr.Usdc.UpgraderV2.Check0",
        "Lift.FreePtr.Usdc.UpgraderV2.Check1",
        "Lift.FreePtr.Usdc.UpgraderV2.Check2",
        "Lift.FreePtr.Usdc.UpgraderV2.Check3",
        "Lift.FreePtr.Usdc.UpgraderV2.Check4",
        "Lift.FreePtr.Usdc.UpgraderV2.Check5",
        "Lift.FreePtr.Usdc.UpgraderV2.Check6",
        "Lift.FreePtr.Usdc.UpgraderV2.Check7",
        "Lift.FreePtr.Usdc.UpgraderV2_1.Ann",
        "Lift.FreePtr.Usdc.UpgraderV2_1.Check",
        "Lift.FreePtr.Usdc.UpgraderV2_1.Check0",
        "Lift.FreePtr.Usdc.UpgraderV2_1.Check1",
        "Lift.FreePtr.Usdc.UpgraderV2_1.Check2",
        "Lift.FreePtr.Usdc.UpgraderV2_1.Check3",
        "Lift.FreePtr.Usdc.UpgraderV2_1.Check4",
        "Lift.FreePtr.Usdc.UpgraderV2_1.Check5",
        "Lift.FreePtr.Usdc.UpgraderV2_1.Check6",
        "Lift.FreePtr.Usdc.UpgraderV2_1.Check7",
        "Lift.FreePtr.Usdc.UpgraderV2_2.Ann",
        "Lift.FreePtr.Usdc.UpgraderV2_2.Check",
        "Lift.FreePtr.Usdc.UpgraderV2_2.Check0",
        "Lift.FreePtr.Usdc.UpgraderV2_2.Check1",
        "Lift.FreePtr.Usdc.UpgraderV2_2.Check10",
        "Lift.FreePtr.Usdc.UpgraderV2_2.Check11",
        "Lift.FreePtr.Usdc.UpgraderV2_2.Check2",
        "Lift.FreePtr.Usdc.UpgraderV2_2.Check3",
        "Lift.FreePtr.Usdc.UpgraderV2_2.Check4",
        "Lift.FreePtr.Usdc.UpgraderV2_2.Check5",
        "Lift.FreePtr.Usdc.UpgraderV2_2.Check6",
        "Lift.FreePtr.Usdc.UpgraderV2_2.Check7",
        "Lift.FreePtr.Usdc.UpgraderV2_2.Check8",
        "Lift.FreePtr.Usdc.UpgraderV2_2.Check9",
        "Lift.Usdc.HistoricalLiftAxioms",
        "Lift.Usdc.HistoricalSpine",
        "Lift.Usdc.Impl.Cert",
        "Lift.Usdc.Impl.Check",
        "Lift.Usdc.Impl.CheckBatch0",
        "Lift.Usdc.Impl.CheckBatch1",
        "Lift.Usdc.Impl.CheckBatch2",
        "Lift.Usdc.Impl.CheckBatch3",
        "Lift.Usdc.Impl.CheckTrie",
        "Lift.Usdc.Impl.GasArithmetic",
        "Lift.Usdc.Impl.GasEntry",
        "Lift.Usdc.Impl.GasEntryAxioms",
        "Lift.Usdc.Impl.GasEntryDispatch",
        "Lift.Usdc.Impl.GasMoveCredit",
        "Lift.Usdc.Impl.GasMoveDebit",
        "Lift.Usdc.Impl.GasMovement",
        "Lift.Usdc.Impl.GasPackedRead",
        "Lift.Usdc.Impl.GasPackedWrite",
        "Lift.Usdc.Impl.GasRequest",
        "Lift.Usdc.Impl.GasReturn",
        "Lift.Usdc.Impl.GasReturnAxioms",
        "Lift.Usdc.Impl.GasSteps",
        "Lift.Usdc.Impl.GasTransfer",
        "Lift.Usdc.Impl.GasTransferAxioms",
        "Lift.Usdc.Impl.Lift",
        "Lift.Usdc.ImplV1.Cert",
        "Lift.Usdc.ImplV1.Check",
        "Lift.Usdc.ImplV1.CheckBatch0",
        "Lift.Usdc.ImplV1.CheckBatch1",
        "Lift.Usdc.ImplV1.CheckTrie",
        "Lift.Usdc.ImplV1.Lift",
        "Lift.Usdc.ImplV1.TransferArithmetic",
        "Lift.Usdc.ImplV2.Cert",
        "Lift.Usdc.ImplV2.Check",
        "Lift.Usdc.ImplV2.CheckBatch0",
        "Lift.Usdc.ImplV2.CheckBatch1",
        "Lift.Usdc.ImplV2.CheckBatch2",
        "Lift.Usdc.ImplV2.CheckTrie",
        "Lift.Usdc.ImplV2.Lift",
        "Lift.Usdc.ImplV2_1.Cert",
        "Lift.Usdc.ImplV2_1.Check",
        "Lift.Usdc.ImplV2_1.CheckBatch0",
        "Lift.Usdc.ImplV2_1.CheckBatch1",
        "Lift.Usdc.ImplV2_1.CheckBatch2",
        "Lift.Usdc.ImplV2_1.CheckTrie",
        "Lift.Usdc.ImplV2_1.Lift",
        "Lift.Usdc.Lib.Cert",
        "Lift.Usdc.Lib.Check",
        "Lift.Usdc.Lib.CheckBatch0",
        "Lift.Usdc.Lib.CheckTrie",
        "Lift.Usdc.Lib.Lift",
        "Lift.Usdc.Lib.Storage",
        "Lift.Usdc.LiftAxioms",
        "Lift.Usdc.Proxy.Cert",
        "Lift.Usdc.Proxy.Check",
        "Lift.Usdc.Proxy.CheckBatch0",
        "Lift.Usdc.Proxy.CheckTrie",
        "Lift.Usdc.Proxy.Control",
        "Lift.Usdc.Proxy.GasEntry",
        "Lift.Usdc.Proxy.GasFrame",
        "Lift.Usdc.Proxy.GasFrameAxioms",
        "Lift.Usdc.Proxy.GasReturn",
        "Lift.Usdc.Proxy.GasRoute",
        "Lift.Usdc.Proxy.GasSlots",
        "Lift.Usdc.Proxy.Lift",
        "Lift.Usdc.UpgraderV2.Cert",
        "Lift.Usdc.UpgraderV2.Check",
        "Lift.Usdc.UpgraderV2.CheckBatch0",
        "Lift.Usdc.UpgraderV2.CheckBatch1",
        "Lift.Usdc.UpgraderV2.CheckBatch10",
        "Lift.Usdc.UpgraderV2.CheckBatch11",
        "Lift.Usdc.UpgraderV2.CheckBatch12",
        "Lift.Usdc.UpgraderV2.CheckBatch13",
        "Lift.Usdc.UpgraderV2.CheckBatch14",
        "Lift.Usdc.UpgraderV2.CheckBatch15",
        "Lift.Usdc.UpgraderV2.CheckBatch16",
        "Lift.Usdc.UpgraderV2.CheckBatch2",
        "Lift.Usdc.UpgraderV2.CheckBatch3",
        "Lift.Usdc.UpgraderV2.CheckBatch4",
        "Lift.Usdc.UpgraderV2.CheckBatch5",
        "Lift.Usdc.UpgraderV2.CheckBatch6",
        "Lift.Usdc.UpgraderV2.CheckBatch7",
        "Lift.Usdc.UpgraderV2.CheckBatch8",
        "Lift.Usdc.UpgraderV2.CheckBatch9",
        "Lift.Usdc.UpgraderV2.CheckTrie",
        "Lift.Usdc.UpgraderV2.Lift",
        "Lift.Usdc.UpgraderV2_1.Cert",
        "Lift.Usdc.UpgraderV2_1.Check",
        "Lift.Usdc.UpgraderV2_1.CheckBatch0",
        "Lift.Usdc.UpgraderV2_1.CheckBatch1",
        "Lift.Usdc.UpgraderV2_1.CheckBatch10",
        "Lift.Usdc.UpgraderV2_1.CheckBatch11",
        "Lift.Usdc.UpgraderV2_1.CheckBatch12",
        "Lift.Usdc.UpgraderV2_1.CheckBatch13",
        "Lift.Usdc.UpgraderV2_1.CheckBatch14",
        "Lift.Usdc.UpgraderV2_1.CheckBatch2",
        "Lift.Usdc.UpgraderV2_1.CheckBatch3",
        "Lift.Usdc.UpgraderV2_1.CheckBatch4",
        "Lift.Usdc.UpgraderV2_1.CheckBatch5",
        "Lift.Usdc.UpgraderV2_1.CheckBatch6",
        "Lift.Usdc.UpgraderV2_1.CheckBatch7",
        "Lift.Usdc.UpgraderV2_1.CheckBatch8",
        "Lift.Usdc.UpgraderV2_1.CheckBatch9",
        "Lift.Usdc.UpgraderV2_1.CheckTrie",
        "Lift.Usdc.UpgraderV2_1.Lift",
        "Lift.Usdc.UpgraderV2_2.Cert",
        "Lift.Usdc.UpgraderV2_2.Check",
        "Lift.Usdc.UpgraderV2_2.CheckBatch0",
        "Lift.Usdc.UpgraderV2_2.CheckBatch1",
        "Lift.Usdc.UpgraderV2_2.CheckBatch10",
        "Lift.Usdc.UpgraderV2_2.CheckBatch11",
        "Lift.Usdc.UpgraderV2_2.CheckBatch12",
        "Lift.Usdc.UpgraderV2_2.CheckBatch13",
        "Lift.Usdc.UpgraderV2_2.CheckBatch14",
        "Lift.Usdc.UpgraderV2_2.CheckBatch15",
        "Lift.Usdc.UpgraderV2_2.CheckBatch16",
        "Lift.Usdc.UpgraderV2_2.CheckBatch17",
        "Lift.Usdc.UpgraderV2_2.CheckBatch18",
        "Lift.Usdc.UpgraderV2_2.CheckBatch19",
        "Lift.Usdc.UpgraderV2_2.CheckBatch2",
        "Lift.Usdc.UpgraderV2_2.CheckBatch20",
        "Lift.Usdc.UpgraderV2_2.CheckBatch21",
        "Lift.Usdc.UpgraderV2_2.CheckBatch22",
        "Lift.Usdc.UpgraderV2_2.CheckBatch3",
        "Lift.Usdc.UpgraderV2_2.CheckBatch4",
        "Lift.Usdc.UpgraderV2_2.CheckBatch5",
        "Lift.Usdc.UpgraderV2_2.CheckBatch6",
        "Lift.Usdc.UpgraderV2_2.CheckBatch7",
        "Lift.Usdc.UpgraderV2_2.CheckBatch8",
        "Lift.Usdc.UpgraderV2_2.CheckBatch9",
        "Lift.Usdc.UpgraderV2_2.CheckTrie",
        "Lift.Usdc.UpgraderV2_2.Lift",
        "Uniswap.V4.Usdc.BalanceQueryTail",
        "Uniswap.V4.Usdc.PackedCountCheck",
        "Uniswap.V4.Usdc.UpgraderFreePtr",
        "Uniswap.V4.Usdc.UpgraderFreePtrAxioms",
        "Uniswap.V4.Usdc.V2Arithmetic",
        "Uniswap.V4.Usdc.V2ArithmeticAxioms",
        "Uniswap.V4.Usdc.V2Guards",
    ],
    "arbitrum-nitro-osp": [
        "Lift.NitroOsp.Bridge.Impl.Answer",
        "Lift.NitroOsp.Bridge.Impl.Cert",
        "Lift.NitroOsp.Bridge.Impl.Check",
        "Lift.NitroOsp.Bridge.Impl.CheckBatch0",
        "Lift.NitroOsp.Bridge.Impl.CheckBatch1",
        "Lift.NitroOsp.Bridge.Impl.CheckTrie",
        "Lift.NitroOsp.Bridge.Impl.Lift",
        "Lift.NitroOsp.Bridge.Impl.Walk",
        "Lift.NitroOsp.Bridge.Proxy.Answer",
        "Lift.NitroOsp.Bridge.Proxy.Cert",
        "Lift.NitroOsp.Bridge.Proxy.Check",
        "Lift.NitroOsp.Bridge.Proxy.CheckBatch0",
        "Lift.NitroOsp.Bridge.Proxy.CheckTrie",
        "Lift.NitroOsp.Bridge.Proxy.Lift",
        "Lift.NitroOsp.Bridge.Proxy.Walk",
        "Lift.NitroOsp.Bridge.Storage",
        "Lift.NitroOsp.Entry.Cert",
        "Lift.NitroOsp.Entry.Check",
        "Lift.NitroOsp.Entry.CheckBatch0",
        "Lift.NitroOsp.Entry.CheckBatch1",
        "Lift.NitroOsp.Entry.CheckBatch2",
        "Lift.NitroOsp.Entry.CheckBatch3",
        "Lift.NitroOsp.Entry.CheckBatch4",
        "Lift.NitroOsp.Entry.CheckBatch5",
        "Lift.NitroOsp.Entry.CheckTrie",
        "Lift.NitroOsp.Entry.Forth",
        "Lift.NitroOsp.Entry.Lift",
        "Lift.NitroOsp.HostIo.Cert",
        "Lift.NitroOsp.HostIo.Check",
        "Lift.NitroOsp.HostIo.CheckBatch0",
        "Lift.NitroOsp.HostIo.CheckBatch1",
        "Lift.NitroOsp.HostIo.CheckBatch2",
        "Lift.NitroOsp.HostIo.CheckBatch3",
        "Lift.NitroOsp.HostIo.CheckBatch4",
        "Lift.NitroOsp.HostIo.CheckTrie",
        "Lift.NitroOsp.HostIo.Forth",
        "Lift.NitroOsp.HostIo.Lift",
        "Lift.NitroOsp.LiftAxioms",
        "Lift.NitroOsp.Math.Cert",
        "Lift.NitroOsp.Math.Check",
        "Lift.NitroOsp.Math.CheckBatch0",
        "Lift.NitroOsp.Math.CheckBatch1",
        "Lift.NitroOsp.Math.CheckBatch2",
        "Lift.NitroOsp.Math.CheckTrie",
        "Lift.NitroOsp.Math.Forth",
        "Lift.NitroOsp.Math.Lift",
        "Lift.NitroOsp.Memory.Cert",
        "Lift.NitroOsp.Memory.Check",
        "Lift.NitroOsp.Memory.CheckBatch0",
        "Lift.NitroOsp.Memory.CheckBatch1",
        "Lift.NitroOsp.Memory.CheckBatch2",
        "Lift.NitroOsp.Memory.CheckTrie",
        "Lift.NitroOsp.Memory.Forth",
        "Lift.NitroOsp.Memory.Lift",
        "Lift.NitroOsp.Prover0.Cert",
        "Lift.NitroOsp.Prover0.Check",
        "Lift.NitroOsp.Prover0.CheckBatch0",
        "Lift.NitroOsp.Prover0.CheckBatch1",
        "Lift.NitroOsp.Prover0.CheckBatch2",
        "Lift.NitroOsp.Prover0.CheckTrie",
        "Lift.NitroOsp.Prover0.Forth",
        "Lift.NitroOsp.Prover0.Lift",
        "Lift.NitroOsp.Prover0.ValueHash",
        "Nitro.Check.Cells",
        "Nitro.Check.Code",
        "Nitro.Check.Control",
        "Nitro.Check.Cothreads",
        "Nitro.Check.Count",
        "Nitro.Check.Current",
        "Nitro.Check.Eaten",
        "Nitro.Check.Execute",
        "Nitro.Check.Follow",
        "Nitro.Check.GlobalState",
        "Nitro.Check.Grow",
        "Nitro.Check.Inbox",
        "Nitro.Check.Indirect",
        "Nitro.Check.Instructions",
        "Nitro.Check.Leaves",
        "Nitro.Check.ListEnd",
        "Nitro.Check.Memory",
        "Nitro.Check.Merkle",
        "Nitro.Check.Model",
        "Nitro.Check.Modules",
        "Nitro.Check.Numbers",
        "Nitro.Check.Operation",
        "Nitro.Check.Parse",
        "Nitro.Check.Preimage",
        "Nitro.Check.Quiet",
        "Nitro.Check.Reading",
        "Nitro.Check.Right",
        "Nitro.Check.Rules",
        "Nitro.Check.Short",
        "Nitro.Check.Shows",
        "Nitro.Check.Sound",
        "Nitro.Check.State",
        "Nitro.Check.Step",
        "Nitro.Check.Strings",
        "Nitro.Check.View",
        "Nitro.Check.Whole",
        "NativePilot.Nitro.Code",
        "NativePilot.Nitro.CodeCheck",
        "NativePilot.Nitro.Commitments",
        "NativePilot.Nitro.Core",
        "NativePilot.Nitro.Entry",
        "NativePilot.Nitro.Host",
        "NativePilot.Nitro.Input",
        "NativePilot.Nitro.Math",
        "NativePilot.Nitro.Memory",
        "NativePilot.Nitro.Modules",
        "NativePilot.Nitro.Native",
        "NativePilot.Nitro.Proof.Fold",
        "NativePilot.Nitro.Proof.FoldCalls",
        "NativePilot.Nitro.Proof.Hashes",
        "NativePilot.Nitro.Proof.Program",
        "NativePilot.Nitro.Proof.Stack",
        "NativePilot.Nitro.Proof.Relation",
        "NativePilot.Nitro.Proof.Blocks",
        "NativePilot.Nitro.Proof.Walk",
        "NativePilot.Nitro.Reads",
        "NativePilot.Nitro.State",
        "NativePilot.Nitro.Table",
        "Nitro.Deployed.Calls",
        "Nitro.Deployed.Encoding",
        "Nitro.Deployed.Frame",
        "Nitro.Deployed.Heap",
        "Nitro.Deployed.Values",
        "Nitro.Osp.Acts",
        "Nitro.Osp.ArbitrumOne",
        "Nitro.Osp.Bridge",
        "Nitro.Osp.BridgeAxioms",
        "Nitro.Osp.BridgeCall",
        "Nitro.Osp.Consumer",
        "Nitro.Osp.Calls",
        "Nitro.Osp.Exact",
        "Nitro.Osp.Example",
        "Nitro.Osp.ExampleHolds",
        "Nitro.Osp.ExampleHoldsAxioms",
        "Nitro.Osp.Getters",
        "Nitro.Osp.Headline",
        "Nitro.Osp.Limits",
        "Nitro.Osp.Native.Axioms",
        "Nitro.Osp.Native.Frame",
        "Nitro.Osp.Native.Getters",
        "Nitro.Osp.Outside",
        "Nitro.Osp.Programs",
        "Nitro.Osp.Reduction",
        "Nitro.Osp.Start",
        "Nitro.Osp.Terms",
        "Nitro.Osp.Unchanging",
        "Nitro.Osp.Verifier",
        "Nitro.Wavm.Arithmetic",
        "Nitro.Wavm.Commitment",
        "Nitro.Wavm.Encoding",
        "Nitro.Wavm.Machine",
        "Nitro.Wavm.Step",
        "Nitro.Wavm.Valid",
        "Nitro.Wavm.ValidAxioms",
        "Nitro.Wavm.ValidExample",
        "Nitro.Wavm.ValidKept",
        "Nitro.Wavm.ValidRules",
        "Nitro.Wavm.ValidStep",
        "Nitro.Wavm.WellFormed",
        "Nitro.Wavm.WellFormedKept",
        "Nitro.Wavm.Witness",
        "Nitro.Wavm.WitnessSize",
    ],
}

COMPOSITION = {
    "Composition.Uniswap.V4.Proof.F3SessionStores": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.F3SessionCallsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Usdc.BehavesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.Behaves": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Proof.IntegrityManagerForwardData": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityManagerDecoder": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.ActionBodies": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.ActionCalls": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.ActionHelpers": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.ActionKit": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.ApprovalNonce": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.ApprovalOperator": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.ApprovalWalk": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.ApproveStore": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.BurnLiquidityQuery": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.BurnReach": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.CallbackActions": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.GasCallbackContinue": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.GasCallbackNotify": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.GasCallbackOwner": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.GasCallbackReply": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.GasMulticall": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.GasUnsubscribe": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.GasUnsubscribeEnds": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.GasWarmCallsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerArgsAt": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerBoundary": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerBurn": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerBurnCall": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerBurnFree": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerBurnFreeSpec": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerBurnNotify": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerBurnSuccess": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerBurnSuccessAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerCallEncoding": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerCallKit": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerDeltasReads": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerEntry": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerEntryActions": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerEntryBurn": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerFiling": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerFmp": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerIncDec": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerIncDecDeltas": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerIncDecSpec": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerKit": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerMemKeep": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerMint": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerMintCall": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerMintDeltas": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerMintPath": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerModifyCall": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerPositionRead": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerSlippage": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerSlippageWalks": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.HandlerSpecsAt": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.ModifyCallHead": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.MulticallData": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.NotifyQuiet": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.OpenAncestorWalks": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.PermitForAllWalk": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.PermitFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.PermitKit": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.PositionLiquiditySite": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.ReplyKit": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.ShellLock": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.ShellLoop": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.ShellReadsWalk": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.SubscribeFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.SubscribePairWalk": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.SubscribeWalk": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.TailKit": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.TransferEntries": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.TransferKit": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.TransferLockCheck": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.TransferLockCheckAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.TransferLockReply": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.TransferLockReplyAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.TransferOwnerEntries": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.TransferOwnerKit": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.TransferOwnerSafe": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.TransferOwnerSafeData": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.TransferSafe": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.TransferSafeData": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Lift.UniswapV4.PositionManager.TransferSites": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Application.CreationTraffic": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Application.CreationTrafficAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Application.MidBlock": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Application.MidBlockBalance": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Application.SystemCalls": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Application.SystemCode": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Application.WithdrawalPayment": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Application.WithdrawalPaymentAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Application.WithdrawalTrace": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Application.WithdrawalTraceAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptanceAdmission": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptanceAdmissionAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptanceAmounts": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptanceAmountsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptanceFromCreation": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptanceFromCreationAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptanceFromReads": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptanceFromReadsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptanceGas": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptanceHolding": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Exec.AcceptanceIntrinsic": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptanceIntrinsicAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptanceMinimaReading": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Exec.AcceptanceOwner": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptanceOwnerAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptancePayment": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptancePaymentAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptancePrestate": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptanceReplay": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptanceSignature": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptanceUsdc": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptanceUsdcAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AcceptanceWithdrawal": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.AdditionsCheck": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Exec.CountercaseCheck": ("alm-proxy", "uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Exec.IntegrityCheck": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Exec.IntegrityCheckSpan": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Exec.IntegrityInterfaceCheck": ("alm-proxy", "uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Exec.Review2CheckReading": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Exec.Review2CheckRemoval": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Exec.TokenCountercaseCheck": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.WidenedRequestCheck": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Exec.WithdrawalCheck": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Exec.WitnessAdditions": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Exec.WitnessCountercase": ("alm-proxy", "uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Exec.WitnessIntegrity": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Exec.WitnessIntegritySpan": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Exec.WitnessIntegritySpanBite": ("alm-proxy", "uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Exec.WitnessReview2History": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Exec.WitnessReview2Setup": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Exec.WitnessReview2Withdrawals": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Exec.WitnessTokenCountercase": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Exec.WitnessWithdrawal": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Headline.Conduct": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Headline.GasFigure": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Headline.Integrity": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Headline.IntegrityAdditions": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Headline.IntegrityRemovals": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Headline.ManagerEmptyForPosm": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Headline.SurfaceChecks": ("alm-proxy", "uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Headline.TokenTheorems": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Headline.Withdrawal": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Headline.WithdrawalByKey": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Headline.WithdrawalCall": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Headline.WithdrawalPays": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Headline.WithdrawalTx": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Headline.WithdrawalTxAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Headline.WithdrawalVia": ("alm-proxy", "uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AddsAsAsked": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AddsAsAskedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AddsAsAskedClosed": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AddsAsAskedClosedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AlmProxyCode": ("alm-proxy", "uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AlmProxyFrame": ("alm-proxy", "uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AlmProxyLines": ("alm-proxy", "uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AlmProxyRequest": ("alm-proxy", "uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedBounds": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedBoundsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedManagerMoves": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedManagerMovesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedManagerSide": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedManagerSideAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedManagerSideBooks": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedManagerSideBooksAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedManagerSideFees": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedManagerSideFeesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedManagerSideReply": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedManagerSideReplyAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedManagerSideSummary": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedManagerSideSummaryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedOwnersClosed": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedOwnersClosedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedReach": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedReachAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedSpine": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedSpineAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedSuccess": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedSuccessAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedUnlockWalk": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AsAskedUnlockWalkAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AttemptChildren": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AttemptChildrenAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.AttemptMembership": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.CallTriedCodeFacts": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.CallTriedCodeFactsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.CallTriedFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.CallTriedFrameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.CallTriedInside": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.CallTriedReached": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.CallTriedReachedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ConductGivesKept": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ConductGivesKeptAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ConductGivesKeptInside": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ConductGivesKeptInsideAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ConductGivesKeptThroughout": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ConductGivesKeptThroughoutAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ConductGivesUndisturbed": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ConductGivesUndisturbedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ConductGivesUndisturbedLanding": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ConductGivesUndisturbedLandingAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ConductGivesUndisturbedThrough": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ConductGivesUndisturbedThroughAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ConductInterface": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ConductWalkEntries": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ConductWalkEntriesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ConductWalkRequests": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ConductWalkRequestsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.DelegateOperandAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ExecutionFork": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ExecutionForkAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.F8OwnerUnlock": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.F8OwnerUnlockAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.FeesOwedInProgress": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.FeesOwedInProgressAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.FeesOwedRemovalPlace": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.FeesOwedReplyBridges": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.FeesOwedSnapshotJoin": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.FeesOwedSnapshotJoinAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.FeesOwedThrough": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.FeesOwedThroughAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.HandlerArgsAtAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.HashedBy": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.HistoricalBurnAmount": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.HistoricalBurnAmountAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.HistoricalBurnDelta": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.HistoricalBurnKey": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.HistoricalBurnMoves": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.HistoricalBurnMovesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.HistoricalBurnWalk": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.HistoricalBurnWalkAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.HistoricalMintAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.HistoricalMintState": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.HistoricalMintWalk": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityActionBridge": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityActionBridgeAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityApprovalEntries": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityApprovalEntriesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityBlockCarry": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityBlockCarryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityBlockCarryConduct": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityBlockCarryConductAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityBlockCarryFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityBridgeIncDec": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityBridgeIncDecAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityBridgeMint": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityBridgeMintAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityBurnBridge": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityBurnBridgeAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityCodeHeld": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityCodeHeldAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityCodeStays": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityDelegates": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityExternalViews": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityExternalViewsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityFallback": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityFallbackAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityFrameRules": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityFrameRulesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityHandlerRules": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityHandlerRulesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityHeadline": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityHeadlineAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityInitializePool": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityInitializePoolAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityInterface": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityInterfaceAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityInv": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityInvAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityKeyFiled": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityKeyFiledAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityManagerForwards": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityManagerForwardsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityManagerSide": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityManagerSideAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityManagerSpan": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityManagerSpanAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityModifyCalls": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityModifyCallsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityMulticall": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityMulticallDelegates": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityMulticallDelegatesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityMulticallSitesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityOtherEntry": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityPermit2": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityPermit2Axioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityPermitEntries": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityPermitEntriesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityPosmStep": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityPosmStepAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityQuiet": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityRequestPosition": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityRequestPositionAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityRequestReach": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityRequestSpares": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityRequestSparesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegritySelfCalls": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegritySelfCallsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityShell": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityShellAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityShellReads": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityShellReadsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityShellReadsHeld": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityShellStatement": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegritySpanBlocks": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegritySpanBlocksAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegritySpanCarry": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegritySpanCarryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegritySpanLock": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegritySpanLockAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegritySpanPrefix": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegritySpanPrefixAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegritySpanRequest": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegritySpanRequestAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegritySpanRequestCarry": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegritySpanRequestCarryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityStoreFree": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegritySubscribe": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegritySubscribeAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityTransfers": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityTransfersAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityUnlockEntry": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityUnlockEntryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityUnlockEntryRows": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityUnlockForwards": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityUnlockForwardsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IntegrityViews": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationCallbackSender": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationLockedWalk": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationLockedWalkAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationLockerCarry": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationLockerCarryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationMintOwnerParts": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationMintOwnerPartsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationMintRequest": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationMintRequestAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationNextId": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationNextIdAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationNextToken": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationNextTokenAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationOwnerCarry": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationOwnerCarryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationPositionWords": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationPositionWordsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationQuietRows": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationRecord": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationRequest": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationRequestAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationRequestOwner": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationRequestOwnerAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationUnlockedWalk": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationUnlockedWalkAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationUntouched": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.IsolationUntouchedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.LiquidityCallBytes": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.LiquidityCallData": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.LiquidityCallDataAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.LiquidityCallRequest": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.LiquidityCallRequestAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintAtCallRequest": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintAtCallRequestAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintBase": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintBaseAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarry": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryAction": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryActionAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryAssembly": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryAssemblyAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryBurnOrder": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryCallGuard": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryCallRecord": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryCallRecordAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryFiled": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryFiledAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryFilingOrder": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryFilingOrderAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryFinal": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryFinalAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryHist": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryHistAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryLiq": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryLiqAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryReduction": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryReductionAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryShell": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryShellAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryWalks": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintCarryWalksAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintPostState": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintPostStateAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintPostWalk": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintPostWrites": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintSparesRequest": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintSparesRequestAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintWindowInv": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.MintWindowInvAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.OperatorHistory": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.OperatorHistoryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.PositionNoSlotCollision": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.PositionNoSlotCollisionAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ProviderChainAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RemovesAsAsked": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RemovesAsAskedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RequestOwnerKept": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RequestOwnerKeptAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RequestSlices": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RoundCallPacket": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RoundCallPacketAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RoundCallWalk": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RoundCallsRequest": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RoundCallsRequestAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RulesAtRoot": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RulesAtRootAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RulesBodyMoves": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RulesBodyMovesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RulesOverMoves": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RulesOverMovesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RulesPrefixMoves": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RulesPrefixMovesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RulesSpineMoves": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.RulesSpineMovesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.SlippageRequest": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.SlippageRequestAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.SpacingAtCall": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.SpacingAtCallAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.TokenBalanceBound": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Proof.TokenBalanceCoverage": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Proof.TokenBalanceWatchAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Proof.TokenExistsRequest": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.TokenExistsRequestAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.TransferOwnerNonzero": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.TransferOwnerNonzeroAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.UsdcCutover": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Proof.WithdrawalAddrWarm": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalAddrWarmAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalB1Axioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalBooksAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalBooksCore": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalBooksCovered": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalBooksWords": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalBooksZero": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.SubscriberFrameRules": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.SubscriberHistory": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.SubscriberHistoryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.SubscriberHistoryCall": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalByKey": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalByKeyAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCallBooks": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCallBooksAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCallEtherPays": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCallEtherPaysAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCallFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCallFrameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCallHeadline": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCallHeadlineAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCallJoin": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCallJoinAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCallKept": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCallKeptAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCallList": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCallPayments": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCallPaymentsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCallSubscribed": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCallSubscribedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCallbackGas": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCallbackReceipts": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCommittedRemoval": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCommittedRemovalAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalCommittedTakes": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalDeltaCount": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalDeltaCountAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalEntryGas": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalEtherPays": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalEtherPaysAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalExact": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalExactAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalExactOwed": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalExactReads": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalExactRun": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalExactSlots": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalExactZero": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalFigureTie": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalFigureTieAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalFundedGrants": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalFundedRun": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoin": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinBooks": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinBooksAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinExec": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinExecAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinHeadline": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinHeadlineAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinHeadlinePremises": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinHeadlinePremisesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinLimit": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinLimitAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinNotified": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinNotifiedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinPayments": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinPaymentsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinPremises": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinPremisesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinRecord": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinRecordAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinRefund": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinRefundAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinSeeds": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinSeedsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinSites": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinSitesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinSubscribed": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinSubscribedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinTx": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinTxAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinTxParts": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinTxPartsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinZero": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalJoinZeroAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalKeepsPartsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalLiquidityKept": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalLiquidityKeptAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalModifyCalldata": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalModifyGas": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalPaymentFloors": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalPaymentFloorsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalPaymentReceipts": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalPayoutKeeps": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalPayoutKeepsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalPayoutKept": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalPayoutKeptAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalPayoutPositionKept": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalPayoutPositionKeptAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalPaysFees": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalPaysFeesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalPaysHeadline": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalPaysHeadlineAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalPaysRemoval": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalPaysUndisturbed": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalPaysUndisturbedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalReachedChild": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalReadings": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalRemovalCallback": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalRemovalKeeps": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalRemovalSolvency": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalRequestEnvelope": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalRequestEnvelopeAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalRequestReceipts": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalRun": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalRunCalls": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalRunSubscribed": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalSubscribedBooks": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalSubscribedBooksAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalSubscribedKept": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalSubscribedKeptAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalSubscribedLeg": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalSubscribedLegAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalSubscribedPosition": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalSubscribedPositionAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalSubscribedRequest": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalSubscribedWorld": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalSubscribedWorldAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalSubscriberSolvency": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalTakeFigure": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalTakeFigureAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalTakeSolvency": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalTakeSolvencyAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Proof.WithdrawalTakeSolvencyCallback": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalTakeSolvencyDebit": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalTakeSolvencyPair": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalTakeSolvencySites": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalTicksLive": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalTransferItems": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalTransferPost": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalTransferPostAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalTransferReturns": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalTransferReturnsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalTransferReturnsTail": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalTxAdmitted": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalTxAdmittedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalUnlockGas": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalUsdcLayout": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Proof.WithdrawalViaAlmProxy": ("alm-proxy", "uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalViaAlmProxyAxioms": ("alm-proxy", "uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalWalkFigure": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalZeroCallbackReceipt": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalZeroCallbackReceiptAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalZeroFinishRemoval": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.WithdrawalZeroFinishRemovalAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ZeroSpacingNested": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ZeroSpacingNestedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ZeroSpacingNoLiquidity": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Proof.ZeroSpacingNoLiquidityAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
    "Composition.Uniswap.V4.Usdc.AdminFacts": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.AdminFactsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.AdminForks": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.AdminForksAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.AdminHistory": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.AdminHistoryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.AdminMiss": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.AdminMissAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.AdminRoot": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.AdminSilence": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.AdminSilenceAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.AllowanceOpenings": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.AllowanceOpeningsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.AllowanceStore": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BalanceHistory": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BalanceHistoryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BalanceQuery": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BalanceQueryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BalanceQueryCall": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BalanceQueryCallAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BalanceQueryRoute": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BalanceQueryRouteAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BalanceQueryRule": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BookCarry": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BookCarryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BookCutover": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BookCutoverAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BookDispatch": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BookDispatchAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BookFrames": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BookFramesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BookHistory": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BookHistoryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BookKeys": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BookKeysAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BookStorage": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.BookStorageAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ChangeAdminEffect": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ChangeAdminEffectAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.CreationBooks": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.CreationBooksAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.CreationReadings": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.CreationReadingsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.FrameInterface": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.HistoricalMembers": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.HistoricalMembersAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.LedgerAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.LinkedLibrary": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.LinkedLibraryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.MainnetAllowance": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.MainnetAllowanceAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.MainnetAssembly": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.MainnetAssemblyAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.MainnetForks": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.MainnetForksAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.MainnetStores": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.MainnetStoresAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ManagerGrant": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ManagerGrantAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ManagerHistory": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ManagerHistoryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ManagerSignature": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ManagerSignatureAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.Migration": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedBalance": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedBurn": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedCount": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedCountAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedFlag": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedFlagFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedFlagFrameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedLedger": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedMigration": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedMigrationAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedMigrationLoop": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedMigrationWrites": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedMint": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedSites": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedSitesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedSupplyAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedTransfer": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedTransferFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedTransferFrameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedWithin": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PackedWithinAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PaymentAnswer": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PaymentAnswerAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PaymentInput": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PaymentInputAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PaymentPayout": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PaymentPayoutAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PaymentSite": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PaymentSiteAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PlacePoints": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.PlacePointsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ProxyCarry": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ProxyCarryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ProxySuccess": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ProxySuccessAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ProxyWalk": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ProxyWalkAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ProxyWindows": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ProxyWithin": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ProxyWithinAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ProxyWithinCount": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ProxyWithinDelegate": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.ProxyWithinSpine": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.QuietFrames": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.QuietFramesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.RuntimeFacts": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.RuntimeFactsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.Seed": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.SeedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.SignedSolvency": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.SignedSolvencyAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.SignedTransfer": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.SignedTransferAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.SlotEight": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.StoreKinds": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.StoreKindsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.StringTail": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.StringTailAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.StringWrite": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.StringWriteAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceAccounting": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceAccountingAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceAfterRead": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceAfterReadAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceAllowanceKeys": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceAllowanceKeysAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceAllowed": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceAllowedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceAtProxy": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceAtProxyAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceAttempt": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceAttemptAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceAvailable": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceAvailableAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceBefore": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceBeforeAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceBlocks": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceBlocksAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceCalls": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceCallsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceCarry": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceCarryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceConduct": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceConductAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceDelegate": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceDelegateAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceEvery": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceEveryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceFlat": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceFlatAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceForward": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceForwardAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceFrames": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceFramesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceInitialized": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceInitializedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceInputs": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceInputsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceInside": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceInsideAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceLedger": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceLedgerAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceLive": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceLiveAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceLiveCalls": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceLiveCallsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceLivePrefix": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceLivePrefixAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceLocal": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceLocalAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceMappings": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceMappingsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceMovement": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceMovementAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceMoves": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceMovesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceOpenSite": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceOpenSiteAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceOther": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceOtherAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceOtherMoves": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceOtherMovesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TracePause": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TracePauseAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TracePayments": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TracePaymentsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceProxyBody": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceProxyBodyAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceRecorded": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceRecordedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceRetained": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceRetainedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceReturned": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceReturnedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceRollback": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceRollbackAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceRoot": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceRootAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceRootCodes": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceRootCodesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceRoute": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceRouteAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceSelectors": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceSelectorsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceSettled": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceSettledAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceSignedMoves": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceSignedMovesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceSlots": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceSlotsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceSpine": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceSpineAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceSupplyMoves": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceSupplyMovesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceTransferMoves": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceTransferMovesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceUsable": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceUsableAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceUse": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceUseAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceVersions": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceVersionsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceVisited": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceVisitedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceWhole": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceWholeAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceWiring": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.TraceWiringAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderCarry": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderCarryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderConduct": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderConductAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderConductCall": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderConductCallAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderConductOrder": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderConductV2Call": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderConductV2_1Call": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderConductV2_2Call": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderDeath": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderDeathAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderJointAdmin": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderJointAdminAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderJointAssembly": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderJointAssemblyAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderKeepsV2": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderKeepsV2_1": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderLifted": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderLiftedAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderPhase": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderPhaseAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderReports": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderReportsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderWalkCommon": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderWindowPhase": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.UpgraderWindowPhaseAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1Admin": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1AdminDispatch": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1ApproveBody": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1ApproveFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1ApproveFrameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1BalancePreservation": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1BurnBody": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1Dispatch": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1DispatchAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1Implementation": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1ImplementationAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1Initialized": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1MintBody": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1Roles": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1RolesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1SpendBody": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1SpendFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1SpendFrameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1SupplyFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1SupplyLedger": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1Tables": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1TablesAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1TransferBody": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1TransferFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1TransferFrameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1TransferLedger": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1TransferLedgerAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1WriteFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V1WriteWalk": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22DomainHash": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22DomainHashAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22DomainName": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22DomainNameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22DomainVersion": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22DomainVersionAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22PermitDigest": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22PermitDigestAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22PermitFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22PermitFrameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22PermitRoute": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22PermitRouteAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignatureBuffer": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignatureBufferAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignatureCall": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignatureCallAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignatureCopy": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignatureCopyAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignatureDelegate": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignatureDelegateAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignatureEncoder": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignatureEncoderAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignatureLibrary": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignatureLibraryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignaturePacket": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignaturePacketAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignatureRecovery": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignatureRecoveryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignatureReply": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignatureResult": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignatureResultAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignatureTest": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignatureTestAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignedPayBody": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignedPayBodyAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignedPayCheck": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignedPayCheckAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignedPayFields": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignedPayFieldsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignedPayFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignedPayFrameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignedPayGuards": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignedPayGuardsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignedPayPack": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignedPayPackAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignedPayRoute": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignedPayRouteAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignedPayTime": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V22SignedPayTimeAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2Accounting": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2AccountingAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2AddressFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2AdminDispatch": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2AdminDispatchAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2ApprovalFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2ApprovalFrameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2ApprovalKeys": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2AuthorizationFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2AuthorizationFrameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2AuthorizationKeys": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2AuthorizationStores": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2AuthorizationStoresAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2BookFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2BookKeys": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2BoolFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2BurnBody": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2BurnFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2BurnFrameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2Classified": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2Digest": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2DigestAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2Dispatch": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2DispatchAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2GrantBody": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2GrantBodyAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2GrantFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2GrantFrameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2GrantKeys": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2GrantOwner": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2GrantOwnerAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2GrantTime": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2Initialized": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2MasterMinter": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2MintBody": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2MintFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2MintFrameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2PaymentFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2PaymentFrameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2PermitBody": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2PermitBodyAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2PermitFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2PermitFrameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2Recovery": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2RecoveryAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2ReplayLedger": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2Rescue": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2RoleFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2RoleFrameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2Roles": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2Signer": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2SignerAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2SpendBody": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2SpendFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2SpendFrameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2StoreDispatch": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2StoreDispatchAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2StringEffects": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2StringEffectsAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2StringGuards": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2StringHeader": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2StringSuffix": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2StringTags": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2TransferBody": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2TransferBodyAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2TransferFrame": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.V2TransferFrameAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.WindowAssembly": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Usdc.WindowAssemblyAxioms": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc"),
    "Composition.Uniswap.V4.Withdrawal": ("uniswap-v4-pool-manager", "uniswap-v4-position-manager"),
}

ROOTS = ["Blanc", "Main"]

def composition_declaration_failures(declarations, contracts):
    """Validate the semantic declarations before any import can be admitted."""
    if not isinstance(declarations, dict) or not declarations:
        return ["COMPOSITION must be a nonempty module-to-family-tuple mapping"]
    failures = []
    for mod, families in declarations.items():
        if (not isinstance(mod, str) or not mod.startswith("Composition.")
                or not mod.removeprefix("Composition.")):
            failures.append(f"COMPOSITION key {mod!r} must name a Composition module")
        if not isinstance(families, tuple) or not families:
            failures.append(f"{mod}: declared families must be a nonempty tuple")
            continue
        seen = set()
        for family in families:
            if not isinstance(family, str) or family not in contracts:
                failures.append(f"{mod}: unknown declared contract family {family!r}")
            elif family in seen:
                failures.append(f"{mod}: duplicate declared contract family {family!r}")
            else:
                seen.add(family)
    return failures


def classify():
    """-> module -> category: shared, root, composition, or a contract family."""
    invalid = composition_declaration_failures(COMPOSITION, CONTRACTS)
    if invalid:
        raise SystemExit("REGRESSION — layering: " + "; ".join(invalid))
    owner = {}
    for group, category in (
        [(mod, "shared") for mod in SHARED]
        + [(mod, "root") for mod in ROOTS]
        + [(mod, "composition") for mod in COMPOSITION]
        + [(mod, name) for name, mods in CONTRACTS.items() for mod in mods]
    ):
        if group in owner:
            raise SystemExit(
                f"REGRESSION — layering: {group} classified twice in this script"
            )
        owner[group] = category
    return owner


def modules_on_disk(root):
    """-> module name -> path, for every Lean module in the repository.

    The walk under `Blanc/` is recursive and names a nested module the way an
    `import` statement spells it: `Blanc/Composition/X.lean` is
    `Composition.X`. A non-recursive listing here would let any module in a
    subdirectory escape check 1 -- and therefore every other check -- without
    anyone editing this file, which is exactly the silent escape check 1
    exists to prevent.
    """
    found = {}
    for name in ("Blanc.lean", "Main.lean"):
        path = os.path.join(root, name)
        if os.path.exists(path):
            found[name[: -len(".lean")]] = path
    src = os.path.join(root, "Blanc")
    for dirpath, dirnames, filenames in os.walk(src):
        dirnames.sort()
        for name in sorted(filenames):
            if not name.endswith(".lean"):
                continue
            path = os.path.join(dirpath, name)
            relative = os.path.relpath(path, src)
            module = relative[: -len(".lean")].replace(os.sep, ".")
            found[module] = path
    return found


class HeaderParseError(Exception):
    """The lexical state of a module header cannot be established safely."""


class HeaderScanner:
    """The small, fail-closed subset of Lean's module-header parser this gate needs.

    Lean 4.32.1 defines a header as an optional `module`, optional `prelude`,
    and zero or more imports in `Lean/Parser/Module/Syntax.lean`.  This scanner
    deliberately does not parse the body: its first non-header command ends
    the scan.  It does, however, lex header trivia itself, because an import is
    allowed to cross physical lines and comments, while import-shaped text in a
    comment or body string is not an import.
    """

    def __init__(self, text):
        self.text = text
        self.i = 0

    def error(self, message):
        line = self.text.count("\n", 0, self.i) + 1
        raise HeaderParseError(f"{message} at header line {line}")

    def skip_trivia(self):
        """Consume whitespace and Lean line/nested-block comments."""
        consumed = False
        while self.i < len(self.text):
            if self.text[self.i].isspace():
                if self.text[self.i] == "\t":
                    self.error("tabs are not allowed")
                self.i += 1
                consumed = True
            elif self.text.startswith("--", self.i):
                newline = self.text.find("\n", self.i + 2)
                self.i = len(self.text) if newline < 0 else newline + 1
                consumed = True
            elif self.text.startswith("/-", self.i):
                # Lean's `/--` and `/-!` doc comments are tokens, not
                # whitespace.  They end the module header just like a first
                # declaration does.
                if self.text.startswith("/--", self.i) or self.text.startswith("/-!", self.i):
                    return consumed, True
                depth = 1
                self.i += 2
                consumed = True
                while depth:
                    if self.i >= len(self.text):
                        self.error("unterminated block comment")
                    if self.text.startswith("/-", self.i):
                        depth += 1
                        self.i += 2
                    elif self.text.startswith("-/", self.i):
                        depth -= 1
                        self.i += 2
                    else:
                        self.i += 1
            else:
                break
        return consumed, False

    def starts_word(self, word):
        if not self.text.startswith(word, self.i):
            return False
        end = self.i + len(word)
        return end == len(self.text) or not self.is_ident_char(self.text[end])

    @staticmethod
    def is_letter_like(char):
        """Lean 4.32.1's `Init.isLetterLike`, copied as ranges rather than guessed."""
        value = ord(char)
        return (
            0x3B1 <= value <= 0x3C9 and value != 0x3BB
        ) or (
            0x391 <= value <= 0x3A9 and value not in (0x3A0, 0x3A3)
        ) or (
            0x3CA <= value <= 0x3FB
        ) or (
            0x1F00 <= value <= 0x1FFE
        ) or (
            0x2100 <= value <= 0x214F
        ) or (
            0x1D49C <= value <= 0x1D59F
        ) or (
            0x00C0 <= value <= 0x00FF and value not in (0x00D7, 0x00F7)
        ) or 0x0100 <= value <= 0x017F

    @staticmethod
    def is_subscript_alnum(char):
        value = ord(char)
        return (
            0x2080 <= value <= 0x2089
            or 0x2090 <= value <= 0x209C
            or 0x1D62 <= value <= 0x1D6A
            or value == 0x2C7C
        )

    @classmethod
    def is_ident_first(cls, char):
        return char == "_" or char.isalpha() or cls.is_letter_like(char)

    @classmethod
    def is_ident_char(cls, char):
        """Lean 4.32.1's `isIdRest`."""
        return (
            char in "_'!?"
            or char.isalnum()
            or cls.is_letter_like(char)
            or cls.is_subscript_alnum(char)
        )

    def take_word(self, word):
        if not self.starts_word(word):
            return False
        self.i += len(word)
        return True

    def scan_string(self):
        """Only used when a string occurs where a header command must begin."""
        self.i += 1
        while self.i < len(self.text):
            if self.text[self.i] == '\"':
                self.i += 1
                return
            if self.text[self.i] == "\\\\":
                self.i += 2
            else:
                self.i += 1
        self.error("unterminated string literal")

    def scan_raw_string(self):
        """Recognize Lean's `r###"..."###` form at header scope."""
        start = self.i
        self.i += 1  # r
        hashes = 0
        while self.i < len(self.text) and self.text[self.i] == "#":
            hashes += 1
            self.i += 1
        if self.i >= len(self.text) or self.text[self.i] != '\"':
            self.i = start
            return False
        self.i += 1
        closer = '\"' + ("#" * hashes)
        end = self.text.find(closer, self.i)
        if end < 0:
            self.error("unterminated raw string literal")
        self.i = end + len(closer)
        return True

    def read_component(self):
        if self.i >= len(self.text):
            return None
        if self.text[self.i] == "«":
            end = self.text.find("»", self.i + 1)
            if end < 0:
                self.error("unterminated quoted identifier")
            component = self.text[self.i + 1:end]
            if not component:
                self.error("empty quoted identifier")
            self.i = end + 1
            return component
        if not self.is_ident_first(self.text[self.i]):
            return None
        start = self.i
        self.i += 1
        while self.i < len(self.text) and self.is_ident_char(self.text[self.i]):
            self.i += 1
        return self.text[start:self.i]

    def read_module_name(self):
        components = []
        component = self.read_component()
        if component is None:
            self.error("expected module identifier after import")
        components.append(component)
        while self.i < len(self.text) and self.text[self.i] == ".":
            self.i += 1
            if self.i >= len(self.text) or self.text[self.i].isspace():
                self.error("incomplete module identifier")
            component = self.read_component()
            if component is None:
                self.error("invalid module identifier")
            components.append(component)
        return tuple(components)

    @staticmethod
    def local_module(components):
        """Map Lean identifier components to this repository's module spelling."""
        if components == ("Blanc",) or components == ("Main",):
            return components[0]
        if len(components) >= 2 and components[0] == "Blanc":
            return ".".join(components[1:])
        return None

    def read_import(self):
        # The toolchain grammar is optional `public`, optional `meta`, `import`,
        # optional `all`, then `identWithPartialTrailingDot`, in exactly this order.
        saw_public = self.take_word("public")
        if saw_public:
            _, ends_header = self.skip_trivia()
            if ends_header:
                return False, None, False, False, False
        saw_meta = self.take_word("meta")
        if saw_meta:
            _, ends_header = self.skip_trivia()
            if ends_header:
                return False, None, False, False, False
        if not self.take_word("import"):
            # Once an import-only modifier has begun a header command, another
            # modifier cannot silently turn it into a body boundary.  In
            # particular Lean rejects `meta public import`; treating it as a
            # declaration would hide the later import from this gate.
            if (saw_public or saw_meta) and (
                self.take_word("public")
                or self.take_word("meta")
                or self.take_word("all")
            ):
                self.error("invalid import modifier order")
            return False, None, False, False, False
        had_trivia, ends_header = self.skip_trivia()
        if ends_header or not had_trivia:
            self.error("expected whitespace and a module identifier after import")
        saw_all = self.take_word("all")
        if saw_all:
            had_trivia, ends_header = self.skip_trivia()
            if ends_header or not had_trivia:
                self.error("expected whitespace and a module identifier after import all")
        return True, self.local_module(self.read_module_name()), saw_public, saw_meta, saw_all

    def imports(self):
        out = []
        saw_module = False
        while True:
            _, ends_header = self.skip_trivia()
            if ends_header:
                return out
            if self.i >= len(self.text):
                return out
            if self.text[self.i] == '"':
                # A literal at header scope cannot be an import.  Scan it only
                # to distinguish a valid body-shaped token from malformed state.
                self.scan_string()
                return out
            if self.text[self.i] == "r" and self.scan_raw_string():
                return out
            if not saw_module and self.take_word("module"):
                saw_module = True
                continue
            if self.take_word("prelude"):
                continue
            recognized, imported, saw_public, saw_meta, saw_all = self.read_import()
            if not recognized:
                # First declaration (or any other non-header command): Lean's
                # header parser has finished, so later text is deliberately out
                # of scope even if it resembles an import command.
                return out
            if (saw_public or saw_meta or saw_all) and not saw_module:
                self.error("public, meta, and all imports require a module header")
            if saw_public and saw_all:
                self.error("public import cannot be combined with all")
            if imported is not None:
                out.append(imported)


def imports_of(path):
    """Return local imports in the Lean module header, failing closed on bad trivia."""
    with open(path, encoding="utf-8") as handle:
        return [module for module in HeaderScanner(handle.read()).imports() if module]


# ---------------------------------------------------------------------------
# Check 5: discovery reachability of the shared stratum.
# ---------------------------------------------------------------------------

COMMON_API = os.path.join("docs", "COMMON_API.md")
PROOF_RECIPES = os.path.join("scripts", "proof-recipes.toml")

# A cited path looks like `Blanc/MemoryImage.lean` in backticks; the registry
# also links them, and a Markdown link's label is the backticked form, so one
# pattern covers both spellings.
CITED_MODULE = re.compile(r"`(Blanc/[A-Za-z0-9_/]+\.lean)`")


# Check 6 (tightened 2026-11-01): a citation counts toward discovery only when
# it sits inside the need-first tree -- the Root section or a need section
# (`## E — execution`, `## I — ...`, ..., `## C — ...`) -- and outside a fenced
# code block. A path mentioned only in the preamble, in the closing
# common-library-first workflow, or in an appended tail below every need
# branch is not reachable by following the branches, which is what the
# registry promises; one citation appended at the end of the file used to
# satisfy this check.
NEED_SECTION = re.compile(r"^## (?:Root\b|[A-Z] — )")


def branch_citations(api_text):
    """Cited module paths that lie inside the need-first tree."""
    cited = set()
    in_branch = False
    in_fence = False
    for line in api_text.splitlines():
        if line.startswith("```"):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        if line.startswith("## "):
            in_branch = bool(NEED_SECTION.match(line))
            continue
        if in_branch:
            cited.update(CITED_MODULE.findall(line))
    return cited


def module_name_of(relative_path):
    """`Blanc/Composition/X.lean` -> `Composition.X`, as the table spells it."""
    trimmed = relative_path[len("Blanc/"):-len(".lean")]
    return trimmed.replace("/", ".")


# ---------------------------------------------------------------------------
# Check 6: every SHARED module is reachable from the need-first registry.
#
# Keyed by module name as the classification table spells it. The value is the
# reason the module is not something an author could be told to find, and it is
# part of the gate: `shared_coverage_failures` rejects an exemption whose module
# is no longer shared, no longer on disk, or now cited, so the table prunes
# itself instead of silently absorbing the next shipped facility.
#
# "It is not documented yet" is not a reason and must not be added here. The
# only admissible reasons are the three shapes below: a module that declares
# nothing, the registry's own machinery, and a control fixture.
# ---------------------------------------------------------------------------

DISCOVERY_EXEMPT = {
    "ProofRecipeTactic": (
        "the need-first registry's own machinery: this is the authoring leaf that "
        "reads the generated recipes, deliberately unreachable from Blanc.lean, so "
        "citing it would point an author at the mechanism instead of a facility"
    ),
    "ProofRecipesGenerated": (
        "generated artifact: it is produced from scripts/proof-recipes.toml by "
        "scripts/generate-proof-recipes.py and carries no hand-authored API"
    ),
}


def shared_coverage_failures(owner, found, citations):
    """Shared modules the need-first registry cannot reach, and stale exemptions.

    Returns (failures, n_shared, n_shared_cited). The exemption table is
    validated in both directions so it cannot drift in either.
    """
    failures = []
    shared = sorted(m for m in found if owner.get(m) == "shared")
    cited = []
    for mod in shared:
        path = "Blanc/" + mod.replace(".", "/") + ".lean"
        if path in citations:
            cited.append(mod)
            if mod in DISCOVERY_EXEMPT:
                failures.append(
                    f"{mod} is exempted from the shared-discovery obligation "
                    f"({DISCOVERY_EXEMPT[mod]}) but {COMMON_API} now cites "
                    f"{path} — remove the DISCOVERY_EXEMPT row so check 6 covers it"
                )
            continue
        if mod in DISCOVERY_EXEMPT:
            continue
        failures.append(
            f"{path} is classified SHARED in scripts/check-layering.py but "
            f"{COMMON_API} never cites it inside the need-first tree (Root or a "
            f"need section, outside fenced code) — a module the repository calls "
            f"contract-neutral and reusable that the need-first registry cannot "
            f"reach; add a branch entry for it, or add a DISCOVERY_EXEMPT row "
            f"stating why it is not a facility an author could be told to find"
        )

    for mod, reason in sorted(DISCOVERY_EXEMPT.items()):
        if mod not in found:
            failures.append(
                f"DISCOVERY_EXEMPT lists {mod} ({reason}), but no such module "
                f"exists — the exemption table is stale"
            )
        elif owner.get(mod) != "shared":
            failures.append(
                f"DISCOVERY_EXEMPT lists {mod} ({reason}), which is classified "
                f"{owner.get(mod)!r} rather than shared — the exemption table is stale"
            )

    if not cited:
        failures.append(
            f"{COMMON_API} cites no shared module at all — check 6 would pass "
            f"over an empty population"
        )
    return (failures, len(shared), len(cited))


def discovery_failures(root, owner):
    """Missing and stale discovery entries for the shared stratum.

    Returns (failures, n_shared_recipes, n_citations). Absent or unreadable
    inputs are failures, not skips.
    """
    failures = []
    api_path = os.path.join(root, COMMON_API)
    registry_path = os.path.join(root, PROOF_RECIPES)

    try:
        with open(api_path, encoding="utf-8") as handle:
            api_text = handle.read()
    except OSError as exc:
        return ([f"cannot read the need-first registry {COMMON_API}: {exc}"], 0, 0)

    try:
        with open(registry_path, "rb") as handle:
            registry = tomllib.load(handle)
    except (OSError, tomllib.TOMLDecodeError) as exc:
        return ([f"cannot read the proof-recipe registry {PROOF_RECIPES}: {exc}"], 0, 0)

    citations = set(CITED_MODULE.findall(api_text))
    reachable = branch_citations(api_text)
    for cited in sorted(citations):
        if not os.path.isfile(os.path.join(root, cited)):
            failures.append(
                f"{COMMON_API} cites {cited}, which does not exist — the "
                f"registry entry is stale"
            )

    shared_owned = []
    for index, recipe in enumerate(registry.get("recipe", [])):
        if not isinstance(recipe, dict) or recipe.get("status") != "active":
            continue
        owner_module = recipe.get("owner_module")
        recipe_id = recipe.get("id", f"recipe[{index}]")
        if not isinstance(owner_module, str) or not owner_module.startswith("Blanc/"):
            failures.append(
                f"{PROOF_RECIPES}: active recipe {recipe_id!r} has no usable "
                f"owner_module — cannot judge its discoverability"
            )
            continue
        if owner.get(module_name_of(owner_module)) != "shared":
            continue
        shared_owned.append(recipe_id)
        if owner_module not in reachable:
            failures.append(
                f"{owner_module} is a shared facility owned by active proof "
                f"recipe {recipe_id!r} but {COMMON_API} never cites it inside "
                f"the need-first tree (Root or a need section) — a reusable "
                f"facility that the need-first registry cannot reach"
            )

    if not citations:
        failures.append(
            f"{COMMON_API} cites no Blanc module at all — the need-first "
            f"registry has been reworded out of this check's sight"
        )
    if not shared_owned:
        failures.append(
            f"{PROOF_RECIPES} has no active recipe owned by a shared module — "
            f"check 5 would pass over an empty population"
        )
    return (failures, len(shared_owned), len(citations))


INVENTORY_DOC = os.path.join("docs", "MODULE_INVENTORY.md")


def load_inventory_generator():
    """scripts/generate-module-inventory.py, loaded beside this script."""
    import importlib.util

    path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        "generate-module-inventory.py")
    spec = importlib.util.spec_from_file_location("module_inventory", path)
    if spec is None or spec.loader is None:
        raise SystemExit(f"REGRESSION — layering: cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def architecture_failures(root, owner, found, compositions):
    """Pure source audit shared by the gate and disposable minimal controls.

    `owner` and `compositions` come from validated classification. No discovery
    surface or Lean elaboration is needed to exercise this import relation.
    """
    failures = []

    for mod in sorted(set(found) - set(owner)):
        failures.append(
            f"{mod} is not classified in scripts/check-layering.py — add it to "
            f"SHARED, a CONTRACTS entry, COMPOSITION, or ROOTS"
        )

    for mod in sorted(set(owner) - set(found)):
        failures.append(
            f"{mod} is classified in scripts/check-layering.py but no such module "
            f"exists — the table is stale"
        )

    for mod in sorted(found):
        category = owner.get(mod)
        if category is None or category == "root":
            continue
        try:
            imports = imports_of(found[mod])
        except HeaderParseError as exc:
            relative = os.path.relpath(found[mod], root)
            failures.append(f"{relative}: cannot determine module header imports: {exc}")
            continue
        for imported in imports:
            target = owner.get(imported)
            if target is None:
                continue
            if target == "root":
                # Roots aggregate; nothing in the graph depends back on them.
                # Only composition is checked here, because a shared or
                # contract module importing a root is already an import cycle
                # the toolchain rejects, while composition is the new category
                # whose one-way relation to the roots this gate must state.
                if category == "composition":
                    failures.append(
                        f"{mod} (composition) imports Blanc.{imported}, a root "
                        f"module — roots aggregate composition, not the reverse"
                    )
                continue
            if target == "composition":
                if category != "composition":
                    failures.append(
                        f"{mod} ({category}) imports Blanc.{imported}, a composition "
                        f"module — the composition stratum is downstream of the "
                        f"shared and contract layers"
                    )
                else:
                    excess = set(compositions[imported]) - set(compositions[mod])
                    if excess:
                        failures.append(
                            f"{mod} (composition) imports Blanc.{imported}, a composition "
                            f"with undeclared family/families {', '.join(sorted(excess))} "
                            f"— imported composition families must be a subset of "
                            f"{', '.join(compositions[mod])}"
                        )
                continue
            if target == "shared":
                continue
            if category == "shared":
                failures.append(
                    f"{mod} (shared) imports Blanc.{imported}, a {target} module — "
                    f"a shared layer must not depend on a contract"
                )
            elif category == "composition":
                if target not in compositions[mod]:
                    failures.append(
                        f"{mod} (composition) imports Blanc.{imported}, owned by "
                        f"undeclared family {target} — declared families: "
                        f"{', '.join(compositions[mod])}"
                    )
            elif target != category:
                failures.append(
                    f"{mod} ({category}) imports Blanc.{imported}, owned by {target} "
                    f"— contracts are siblings; factor the shared part upstream"
                )

    return failures


LIVE_SET = os.path.join("scripts", "live-set.toml")


def live_set_failures(root, owner, found, contracts, compositions):
    """Checks (a) and (b) of the live set (`scripts/live-set.toml`).

    (a) CONTRACTS has exactly the live keys, and no released key appears in
        CONTRACTS or as a COMPOSITION family.
    (b) A module on disk that a release manifest lists and nothing live
        classifies fails by name, so a released family can't come back
        without a restore.
    -> (failures, number of live keys, number of released keys).
    """
    import json

    path = os.path.join(root, LIVE_SET)
    try:
        with open(path, "rb") as handle:
            table = tomllib.load(handle)
    except (OSError, tomllib.TOMLDecodeError) as exc:
        return [f"cannot read the live set {LIVE_SET}: {exc}"], 0, 0
    failures = []
    live = table.get("live")
    if not isinstance(live, dict) or not live:
        return [f"{LIVE_SET}: [live] must be a nonempty table of key = reason"], 0, 0
    for key, reason in live.items():
        if not isinstance(reason, str) or not reason.strip():
            failures.append(f"{LIVE_SET}: live key {key} has no reason")
    for key in sorted(set(contracts) - set(live)):
        failures.append(
            f"CONTRACTS has {key}, which {LIVE_SET} does not list as live — "
            f"list it under [live] or release it"
        )
    for key in sorted(set(live) - set(contracts)):
        failures.append(f"{LIVE_SET} lists {key} as live, but CONTRACTS has no such key")
    released = table.get("released", [])
    if not isinstance(released, list):
        return failures + [f"{LIVE_SET}: [[released]] must be an array of tables"], len(live), 0
    released_keys = {}
    for entry in released:
        if not isinstance(entry, dict):
            failures.append(f"{LIVE_SET}: a [[released]] entry is not a table")
            continue
        missing = [f for f in ("key", "tag", "commit", "manifest")
                   if not isinstance(entry.get(f), str) or not entry.get(f)]
        if missing:
            failures.append(f"{LIVE_SET}: [[released]] entry lacks {', '.join(missing)}")
            continue
        key = entry["key"]
        if key in released_keys:
            failures.append(f"{LIVE_SET}: {key} is released twice")
        released_keys[key] = entry
        if key in live:
            failures.append(f"{LIVE_SET}: {key} is both live and released")
        if key in contracts:
            failures.append(f"released key {key} ({entry['tag']}) is still in CONTRACTS")
        for mod, families in sorted(compositions.items()):
            if key in families:
                failures.append(
                    f"{mod} (composition) declares released family {key} ({entry['tag']})"
                )
        manifest_path = os.path.join(root, entry["manifest"])
        try:
            with open(manifest_path, encoding="utf-8") as handle:
                manifest = json.load(handle)
        except (OSError, ValueError) as exc:
            failures.append(f"{key}: cannot read release manifest {entry['manifest']}: {exc}")
            continue
        modules = manifest.get("modules") if isinstance(manifest, dict) else None
        if not isinstance(modules, list) or not modules:
            failures.append(f"{key}: release manifest {entry['manifest']} lists no modules")
            continue
        for mod in sorted(set(modules) & set(found)):
            if mod not in owner:
                failures.append(
                    f"{mod} belongs to released key {key} ({entry['tag']}) — "
                    f"restore the family or remove the module"
                )
    return failures, len(live), len(released_keys)


# ---------------------------------------------------------------------------
# Check 11 (2026-11-08, whitelist W4): shared documents name no contract family.
#
# README.md, PORTING.md, docs/COMMON_API.md and scripts/GATES.md describe the
# shared library and the gates; a family's uses of the shared API live in its
# claim-map file, docs/claim-map/<key>.md, which a release takes whole. A token
# `Blanc/X/Y.lean` or `Blanc.X.Y...` fails here when the module it names, or a
# directory whose modules all belong to one family, is a contract or
# composition module of any family, live or released (a released family's
# modules come from its release manifest). DOC_LAYERING_ALLOWED lists the lines
# that could not move without rewording; each entry must still match a
# violation, and the table's size is pinned by DOC_LAYERING_ALLOWED_COUNT.
# ---------------------------------------------------------------------------

SHARED_DOCS = ("README.md", "PORTING.md", "docs/COMMON_API.md", "scripts/GATES.md")
DOC_TOKEN = re.compile(r"Blanc(?:[./][A-Za-z0-9_'!?]+)+")

DOC_LAYERING_ALLOWED = []
DOC_LAYERING_ALLOWED_COUNT = 0


def family_modules(root, owner, found):
    """{module: family} for every contract or composition module, live or released."""
    import json

    families = {}
    for mod in found:
        category = owner.get(mod)
        if category == "composition":
            families[mod] = "composition " + ", ".join(COMPOSITION.get(mod, ()))
        elif category not in (None, "shared", "root"):
            families[mod] = category
    try:
        with open(os.path.join(root, LIVE_SET), "rb") as handle:
            released = tomllib.load(handle).get("released", [])
    except (OSError, tomllib.TOMLDecodeError):
        released = []
    for entry in released if isinstance(released, list) else []:
        try:
            with open(os.path.join(root, entry["manifest"]), encoding="utf-8") as handle:
                manifest = json.load(handle)
        except (OSError, ValueError, KeyError, TypeError):
            continue
        for mod in manifest.get("modules", []) if isinstance(manifest, dict) else []:
            families.setdefault(mod, f"{entry.get('key')} (released)")
    return families


def doc_layering_failures(root, owner, found):
    """-> (failures, number of shared docs read, allowed lines used)."""
    families = family_modules(root, owner, found)
    shared = {m for m in found if m not in families}
    owners = {}
    for mod in list(families) + list(shared):
        parts = mod.split(".")
        for i in range(1, len(parts)):
            owners.setdefault(".".join(parts[:i]), set()).add(families.get(mod, "shared"))
    directory = {d: next(iter(f)) for d, f in owners.items() if len(f) == 1 and "shared" not in f}

    def family(token):
        parts = token.removesuffix(".lean").replace("/", ".").split(".")[1:]
        for i in range(len(parts), 0, -1):
            prefix = ".".join(parts[:i])
            if prefix in families:
                return families[prefix]
            if prefix in directory:
                return directory[prefix]
        return None

    failures, used, read = [], set(), 0
    for doc in SHARED_DOCS:
        path = os.path.join(root, doc)
        if not os.path.exists(path):
            continue
        read += 1
        with open(path, encoding="utf-8") as handle:
            lines = handle.read().splitlines()
        for number, line in enumerate(lines, 1):
            named = sorted({f for f in (family(t) for t in DOC_TOKEN.findall(line)) if f})
            if not named:
                continue
            allowed = [i for i, (d, needle) in enumerate(DOC_LAYERING_ALLOWED)
                       if d == doc and needle in line]
            if allowed:
                used.update(allowed)
                continue
            failures.append(
                f"{doc}:{number} names a module of {', '.join(named)} — a shared document "
                f"names no contract family; move the passage into that family's "
                f"docs/claim-map/<key>.md under \"Uses of the shared API\""
            )
    for i, (doc, needle) in enumerate(DOC_LAYERING_ALLOWED):
        if i not in used and os.path.exists(os.path.join(root, doc)):
            failures.append(f"DOC_LAYERING_ALLOWED entry no longer matches a violation in {doc}: "
                            f"{needle!r} — remove it")
    if len(DOC_LAYERING_ALLOWED) != DOC_LAYERING_ALLOWED_COUNT:
        failures.append(f"DOC_LAYERING_ALLOWED has {len(DOC_LAYERING_ALLOWED)} entries; "
                        f"DOC_LAYERING_ALLOWED_COUNT says {DOC_LAYERING_ALLOWED_COUNT}")
    return failures, read, len(used)


def load_root_generator():
    """scripts/generate-root.py, loaded beside this script."""
    import importlib.util

    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "generate-root.py")
    spec = importlib.util.spec_from_file_location("root_generator", path)
    if spec is None or spec.loader is None:
        raise SystemExit(f"REGRESSION — layering: cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main(argv):
    root = None
    args = list(argv[1:])
    while args:
        arg = args.pop(0)
        if arg == "--root":
            if not args:
                raise SystemExit("REGRESSION — layering: --root needs a directory")
            root = args.pop(0)
        else:
            raise SystemExit(f"REGRESSION — layering: unknown argument {arg!r}")
    if root is None:
        root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

    owner = classify()
    found = modules_on_disk(root)
    if not found:
        raise SystemExit(f"REGRESSION — layering: no Lean modules found under {root}")

    failures = architecture_failures(root, owner, found, COMPOSITION)

    discovery, n_shared_recipes, n_citations = discovery_failures(root, owner)
    failures.extend(discovery)

    api_path = os.path.join(root, COMMON_API)
    try:
        with open(api_path, encoding="utf-8") as handle:
            citations = branch_citations(handle.read())
    except OSError as exc:
        failures.append(f"cannot read the need-first registry {COMMON_API}: {exc}")
        citations = set()
    coverage, n_shared, n_shared_cited = shared_coverage_failures(
        owner, found, citations
    )
    failures.extend(coverage)

    # Check 7: the generated shared-module inventory matches its generator,
    # which renders it from this table, the modules' own headers and the
    # registry's need-tree citations (scripts/generate-module-inventory.py).
    inventory = load_inventory_generator()
    failures.extend(inventory.check(root, sys.modules[__name__], owner))

    # Checks 8 and 9: the live set (scripts/live-set.toml) agrees with
    # CONTRACTS, and no released family's module is back on disk.
    live_failures, n_live, n_released = live_set_failures(
        root, owner, found, CONTRACTS, COMPOSITION
    )
    failures.extend(live_failures)

    # Check 10: Blanc.lean matches its generator (scripts/generate-root.py).
    failures.extend(load_root_generator().check(root, sys.modules[__name__], owner))

    # Check 11: shared documents name no contract family.
    doc_failures, n_docs, n_allowed = doc_layering_failures(root, owner, found)
    failures.extend(doc_failures)

    for line in failures:
        print(f"LAYERING — {line}")
    n_checked = sum(1 for m in found if owner.get(m) not in (None, "root"))
    if failures:
        print(
            f"REGRESSION — layering: {len(failures)} violation(s) across "
            f"{len(CONTRACTS)} contract(s), {len(found)} module(s)"
        )
        return 1
    n_composition = sum(1 for m in found if owner.get(m) == "composition")
    print(
        f"OK — layering: {len(CONTRACTS)} contract(s) are siblings; "
        f"{len(found)} module(s) classified, {n_checked} non-root checked, "
        f"{n_composition} composition module(s) downstream, "
        f"no cross-contract, inverted or undeclared-family composition import; "
        f"{n_shared_recipes} shared facility recipe(s) reachable from "
        f"{n_citations} need-first registry citation(s), none stale; "
        f"{n_shared_cited}/{n_shared} shared module(s) cited by the need-first "
        f"registry, {len(DISCOVERY_EXEMPT)} exempt with a stated reason; "
        f"{INVENTORY_DOC} matches its generator; "
        f"live set: {n_live} key(s) live, {n_released} released; "
        f"Blanc.lean matches its generator; {n_docs} shared document(s) name no "
        f"contract family outside {n_allowed} listed line(s)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))

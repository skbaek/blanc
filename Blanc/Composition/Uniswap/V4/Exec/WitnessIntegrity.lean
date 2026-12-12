import Blanc.Composition.Uniswap.V4.Exec.WitnessAdditions
import Blanc.Composition.Uniswap.V4.Exec.IntegrityCheck

/-!
# The position-integrity statement's second conclusion as first drafted, refuted by execution

Goal rule 4.1.14 for `v4_position_kept_headline` (`Headline/Integrity.lean`), on the scenario of
the evidence note `d14-integrity-price-20261210.md`, section 2. Jaune runs the deployed position
manager (`Posm.code` at `Posm.addr`) against the deployed manager in the world of
`Exec/WitnessAdditions.lean`:

* Alice (the harness's `sender`, an account with no code) mints position `1` on pool A; it has no
  subscriber and no approved address, and Bob is no operator of hers. The world after the minting,
  with Bob's code placed, is `read`: the reading.
* Alice calls `safeTransferFrom(Alice, Bob, 1)` on the position manager, with each of its two
  selectors (`0x42842e0e`, and `0xb88d4fde` with empty data), each from `read`.
* Bob is a stub (`bobCode`, hand-assembled, byte table below). Whoever calls it, it calls its caller
  with `transferFrom(address(this), from, tokenId)`, `from` and `tokenId` being the second and third
  words of its calldata (for `onERC721Received(operator, from, tokenId, data)`: Alice and `1`),
  reverts if that call fails, and returns the magic word `0x150b7a02`.

What is evaluated, through the checks of `Exec/IntegrityCheck.lean`, each proved sound, on the item
`executionDid` gives for the transaction (a block's `blockDid` is the list of these):

1. the run succeeds; at its end Alice owns the position again, and `SamePosition 1 read end` holds,
   and so does it from the call's start world (the first conclusion's content);
2. `KeptAtEnds read 1 [run]`, which is `KeptBy` as first drafted (`keptAtEnds_of_check`), with
   Alice's call the only call in the trace sent by an account that may act at `read`;
   `NoPermitAccepted Alice 1 [run]`, the signature premise as narrowed on 2026-12-10, and
   `NoCallFromZero [run]`;
3. where the call to Bob's `onERC721Received` starts, and where Bob's nested `transferFrom`
   starts, `Lp.ApprovedOrOwner · Bob 1` is true, while at `read` it is false
   (`s2_fails_of_check`): the second conclusion's implication fails at those worlds, which are
   call starts in later blocks (`NobodyNewInState`);
4. repair (b), taken on 2026-12-10 (`KeptBy`'s third part, `Headline/Integrity.lean`):
   `nestedViolationB` finds Bob at the nested starts, so `KeptBy` is false on this trace in any
   history that keeps Bob's operator word apart (`not_keptBy_of_check`; since 2026-12-11 `KeptBy`'s
   parts 2 and 3 speak only of such accounts): the repaired premise excludes it;
5. the conclusion the withdrawal statement reads (`LeftTheSame`, section 6 of
   `Headline/Integrity.lean`) is false on this trace (`not_leftTheSame_of_check`): Bob's
   `transferFrom` is a call by an account that may act where it starts, and it changes the owner.
   So the first draft of the premise would have failed that conclusion as well.

**The honest run.** Alice owns positions `1` and `2` (the reading) and sends an increase of
position `2`. On it the repaired premise is true, `KeptBy hist read 1 run [run]` for any history and
`run` (`keptBy_of_check`), with
`NoPermitAccepted` and `NoCallFromZero`; position `1` is the same at the end; nobody can act on
it, where any call of the trace starts, who could not at the reading (checked for every account
by `noNewActorB`, the content of `NobodyNewIn`); and `LeftTheSame 1 [run]` holds
(`leftTheSameB_iff`).

**The span of the companion statement** (`v4_position_kept_throughout`). Every check here reads a
list of top-level calls with what each did. What a completed block did (`blockDid`) and what a
block in progress did before a transaction (`didSoFar`) are both such lists, so the checks above
are the same for the block in progress up to a landing. The inside of a withdrawal is not run
here: in the executed withdrawals (`Exec/WitnessWithdrawal.lean`) outside code makes no call to
the position manager, so the premise would hold there with nothing to be about.

Controls, each run every build: with `keeperCode` in place of Bob (it returns the magic word and
keeps the token), the run succeeds, Bob owns the position at the end, and `SamePosition 1 read end`
is false; and the check of `KeptBy`'s first two parts is then false too (Alice's call does not
leave the position the same).

Not evaluated: the statement's history premises (`UnderManagerForks`, `ContractsInPlaceBy`,
`ExistsAtBlockEnd`'s block end) and its two hash premises (`PositionSlotsApart`,
`CallersSlotsApart`, and the `PosmSlotsApart hist read 1 Bob []` premise of the second conclusion):
the contracts are placed in a constructed world, not created in a history, so there is no history
to read them in. The module fails to build if any check differs from what is printed as expected.
-/

namespace Blanc.V4.Witness.Integrity

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Exec Blanc.V4.Headline
  Blanc.V4.Witness.Additions

/-! ### Bob -/

/-- Bob's address. -/
def bob : Address := 0x0000000000000000000000000000000000000b0b

/-- Alice: the harness's sender. -/
def alice : Address := sender

/-- Bob's code. Byte offsets:
`00 PUSH4 23b872dd; 05 PUSH1 e0; 07 SHL; 08 PUSH0; 09 MSTORE` (selector of `transferFrom` at
memory 0); `0a ADDRESS; 0b PUSH1 04; 0d MSTORE` (Bob); `0e PUSH1 24; 10 CALLDATALOAD; 11 PUSH1 24;
13 MSTORE` (`from`); `14 PUSH1 44; 16 CALLDATALOAD; 17 PUSH1 44; 19 MSTORE` (`tokenId`);
`1a PUSH0 PUSH0; 1c PUSH1 64; 1e PUSH0 PUSH0; 20 CALLER; 21 GAS; 22 CALL` (to the caller, 100 bytes,
no value); `23 PUSH1 29; 25 JUMPI; 26 PUSH0 PUSH0 REVERT; 29 JUMPDEST; 2a PUSH4 150b7a02;
2f PUSH1 e0 SHL; 32 PUSH0 MSTORE; 34 PUSH1 20 PUSH0 RETURN`. -/
def bobCodeHex : String :=
  "6323b872dd60e01b5f52306004526024356024526044356044525f5f60645f5f335af1" ++
    "6029575f5ffd5b63150b7a0260e01b5f5260205ff3"

/-- The control's code: it returns the magic word and does nothing else. -/
def keeperCodeHex : String := "63150b7a0260e01b5f5260205ff3"

def bobCode : ByteArray := codeOf bobCodeHex
def keeperCode : ByteArray := codeOf keeperCodeHex

#guard bobCode.size = 56
#guard bobCode.get! 0x29 = 0x5b
#guard keeperCode.size = 14

def selTransferFrom : Nat := selector "transferFrom(address,address,uint256)"
def selSafe3 : Nat := selector "safeTransferFrom(address,address,uint256)"
def selSafe4 : Nat := selector "safeTransferFrom(address,address,uint256,bytes)"
def selReceived : Nat := selector "onERC721Received(address,address,uint256,bytes)"

#guard selTransferFrom = 0x23b872dd
#guard selSafe3 = 0x42842e0e
#guard selSafe4 = 0xb88d4fde
#guard selReceived = 0x150b7a02

/-- Place code at an address (no storage, no ether). -/
def withCode (w : World) (a : Address) (code : ByteArray) : World :=
  ⟨w.state.insert a ⟨1, 0, storageOf [], code⟩, w.transientStorage, w.storageWrites⟩

def safe3 (t : Nat) : Bytes := sel4 "safeTransferFrom(address,address,uint256)" ++ a32 alice ++ a32 bob ++ w32 t
def safe4 (t : Nat) : Bytes :=
  sel4 "safeTransferFrom(address,address,uint256,bytes)" ++ a32 alice ++ a32 bob ++ w32 t ++ w32 0x80 ++ w32 0

/-! ### Reading the trace -/

/-- The calls of a trace, in the order they start. -/
def callsOf (items : List Item) : List (Call × List Item × World) :=
  (everywhere items).filterMap fun
    | .call made inside after => some (made, inside, after)
    | .step _ => none

def hexAddr (a : Address) : String := s!"0x{String.ofList (Nat.toDigits 16 a.toNat)}"

def printTrace (t : U256) (read : World) (items : List Item) : IO Unit := do
  let mut i := 0
  for (made, _, after) in callsOf items do
    IO.println s!"  call {i}: {hexAddr (sentBy made)} -> {hexAddr made.message.context.recipient}, selector 0x{String.ofList (Nat.toDigits 16 (calldataSelector made.message.context.calldata))}, {if succeeded made.result then "ok" else "failed"}; owner of {t.toNat} at start {hexAddr (Lp.owner made.start t)}, at return {hexAddr (Lp.owner after t)}; sender may act at read: {approvedOrOwnerB read (sentBy made) t}"
    i := i + 1

def selOf (made : Call) : Nat := calldataSelector made.message.context.calldata

/-! ### The runs -/

/-- The world after Alice's minting, and the position. -/
def mintedWorld : IO World := do
  let w ← sessionOn world0 [mgr (callInitialize keyA sqrt0)]
  let mint : Addition := .mint keyA (tickIx (-600)) (tickIx 1200) 1
  let r ← runAdd w mint (askOf (10 ^ 18) (10 ^ 30) (10 ^ 30) []) paySettling
  pure (nextTx r.after)

/-- The scenario with one selector's request. -/
def scenario (w0 : World) (name : String) (data : Bytes) : IO Unit := do
  let t : U256 := (1 : Nat).toU256
  let read := withCode w0 bob bobCode
  IO.println s!"== {name}: Alice sends safeTransferFrom(Alice, Bob, 1); Bob's onERC721Received sends transferFrom(Bob, Alice, 1)"
  check (Lp.owner read t == alice) "at read Alice owns position 1"
  check (!Lp.hasSubscriber read t && Lp.approved read t == 0) "at read: no subscriber, no approved address"
  check (approvedOrOwnerB read alice t) "at read Alice may act on 1"
  check (!approvedOrOwnerB read bob t) "at read Bob may not act on 1 (not owner, not approved, no operator of Alice)"
  let r ← IO.ofExcept ((ran? read alice Posm.addr 0 data).mapError IO.userError)
  let items : List Item := [.call r.made r.inside r.after]
  printTrace t read items
  -- 1
  check true "1. the run succeeds"
  check (Lp.owner r.after t == alice) "1. at the end Alice owns position 1"
  check (samePositionB t read r.after) "1. SamePosition 1 read end (samePositionB_iff)"
  check (samePositionB t r.made.start r.after) "1. SamePosition 1 start end, for Alice's call"
  -- 2
  check (keptByB read t items) "2. KeptAtEnds read 1 [run]: KeptBy as first drafted (keptAtEnds_of_check)"
  check (samePositionB t r.made.start r.after && noNewActorB r.made.start r.after t)
    "2. KeptBy's first two parts for Alice's call itself"
  let members := (callsOf items).filter fun (m, _, _) => approvedOrOwnerB read (sentBy m) t
  check (members.length == 1 && members.all (fun (m, _, _) => sentBy m == alice && m.caller.isNone))
    s!"2. the only call by an account that may act at read is Alice's own ({members.length})"
  check (noPermitB alice t items) "2. NoPermitAccepted Alice 1 [run] (noPermit_of_check)"
  check (noCallFromZeroB items) "2. NoCallFromZero [run] (noCallFromZero_of_check)"
  -- 3
  let cb := (callsOf items).filter fun (m, _, _) =>
    m.message.context.recipient == bob && selOf m == selReceived
  let nested := (callsOf items).filter fun (m, _, _) =>
    sentBy m == bob && m.message.context.recipient == Posm.addr && selOf m == selTransferFrom
  check (cb.length == 1 && nested.length == 1) "3. one onERC721Received call to Bob, one transferFrom by Bob"
  for (what, (m, _, _)) in [("onERC721Received", cb), ("Bob's transferFrom", nested)].flatMap (fun (x, l) => l.map (x, ·)) do
    IO.println s!"  at the start of {what}: owner {hexAddr (Lp.owner m.start t)}; ApprovedOrOwner seen Bob 1 = {approvedOrOwnerB m.start bob t}; ApprovedOrOwner read Bob 1 = {approvedOrOwnerB read bob t}"
    check (approvedOrOwnerB m.start bob t && !approvedOrOwnerB read bob t)
      s!"3. S2 fails where {what} starts (s2_fails_of_check)"
  -- 4
  let vs := nestedViolationB read t items
  for v in vs do
    IO.println s!"  (b) violation: inside Alice's call, the call {hexAddr (sentBy v.nested)} -> {hexAddr v.nested.message.context.recipient} selector 0x{String.ofList (Nat.toDigits 16 (selOf v.nested))} starts with {hexAddr v.account} able to act"
  check (!vs.isEmpty && vs.all (·.account == bob)) s!"4. the repaired KeptBy is false on this trace where Bob's operator word is kept apart (not_keptBy_of_check); {vs.length} violations, all Bob"
  -- 5
  check (!leftTheSameB t items) "5. LeftTheSame 1 [run] is false on this trace (not_leftTheSame_of_check)"

/-- The control: Bob keeps the token. -/
def control (w0 : World) : IO Unit := do
  let t : U256 := (1 : Nat).toU256
  let read := withCode w0 bob keeperCode
  IO.println "== control: Bob's code returns the magic word and keeps the token"
  let r ← IO.ofExcept ((ran? read alice Posm.addr 0 (safe3 1)).mapError IO.userError)
  let items : List Item := [.call r.made r.inside r.after]
  printTrace t read items
  check (Lp.owner r.after t == bob) "control: at the end Bob owns position 1"
  check (!samePositionB t read r.after) "control: SamePosition 1 read end is false"
  check (!keptByB read t items) "control: the check of KeptBy's first two parts is false (Alice's call changed the position)"
  check (!leftTheSameB t items) "control: LeftTheSame 1 [run] is false (not_leftTheSame_of_check)"

/-- The honest run: Alice owns positions 1 and 2, and increases position 2. -/
def honest (w0 : World) : IO Unit := do
  let t : U256 := (1 : Nat).toU256
  let t2 : U256 := (2 : Nat).toU256
  IO.println "== honest run: Alice owns positions 1 and 2 and sends an increase of position 2"
  let mint2 : Addition := .mint keyA (tickIx (-600)) (tickIx 1200) 1
  let m ← runAdd w0 mint2 (askOf (10 ^ 18) (10 ^ 30) (10 ^ 30) []) paySettling
  let read := nextTx m.after
  check (Lp.owner read t == alice && Lp.owner read t2 == alice) "at read Alice owns positions 1 and 2"
  check (approvedOrOwnerB read alice t) "at read Alice may act on 1"
  let r ← runAdd read (.increase 2) (askOf (5 * 10 ^ 17) (10 ^ 30) (10 ^ 30) []) paySettling
  let items : List Item := [.call r.made r.inside r.after]
  printTrace t read items
  check (Lp.liquidity read t2 < Lp.liquidity r.after t2) "the run raised position 2's liquidity"
  let members := (callsOf items).filter fun (m, _, _) =>
    runsPosmB m.message.context && approvedOrOwnerB read (sentBy m) t
  check (!members.isEmpty) s!"calls to the position manager by an account that may act on 1 at read: {members.length}"
  check (keptByB read t items && nestedClauseB read t items) "the repaired KeptBy hist read 1 run [run] is true, for any hist and run (keptBy_of_check)"
  check (nestedViolationB read t items).isEmpty "no violation of the nested clause is found"
  check (noPermitB alice t items) "NoPermitAccepted Alice 1 [run] (noPermit_of_check)"
  check (noCallFromZeroB items) "NoCallFromZero [run] (noCallFromZero_of_check)"
  check (samePositionB t read r.after) "SamePosition 1 read end (samePositionB_iff)"
  check ((callsOf items).all fun (m, _, _) => noNewActorB read m.start t)
    s!"nobody may act on 1, where any of the {(callsOf items).length} calls starts, who could not at read (noNewActor_of_check)"
  check (leftTheSameB t items) "LeftTheSame 1 [run] (leftTheSameB_iff)"

#eval show IO Unit from do
  let w0 ← mintedWorld
  scenario w0 "selector 0x42842e0e" (safe3 1)
  scenario w0 "selector 0xb88d4fde, empty data" (safe4 1)
  control w0
  honest w0
  IO.println "== S2 as first drafted is refuted on both runs with every premise evaluated here holding; the repaired premise is false there and true on the honest run; the control bites"

end Blanc.V4.Witness.Integrity

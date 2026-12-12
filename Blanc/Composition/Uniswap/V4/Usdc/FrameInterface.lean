import Blanc.Composition.Uniswap.V4.Headline.TokenTheorems
import Blanc.Lift.Store

/-!
# USDC's frame interface: what each implementation's frames give the history (statement only)

Goal `blanc-uniswap-line-v1`, the USDC pre-Cancun route (draft 2 of the interface, after WSL's
response of 2026-12-11). Two machines meet here:

* **the implementation side** (WSL) proves, from each implementation's certified bytes, the frame
  facts (A) `UsdcAllowanceFrame`, (B) `UsdcLedgerFrame`, (C) `UsdcCutover`, (D)
  `UsdcDelegatesOnly` and `LibraryPersists`, and (E) `UsdcFrameKeeps`;
* **the history side** (the Mac) carries them across blocks, from the seed to the manager's
  creation: proxy dispatch, upgrade windows, rollbacks, settlement and forks.

The unit is **one committed frame running an implementation in USDC's storage context**
(`UsdcFrame`): a frame whose recipient is `usdc` and whose code is one of the four
implementations, entered by the proxy's `DELEGATECALL` (so its caller is the proxy's caller).
A frame that does not commit reverts USDC's storage; that is the history side's (rollback).

Nothing here depends on an unwritten lift: the implementations' bytes and the linked library's are
parameters (`UsdcCodes`), to be supplied by WSL's byte-identity rows.

Statement only: definitions and `Prop`-valued structures, and two sanity lemmas by `rfl`.
-/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## 1. The implementations and their balance readers -/

/-- **USDC's four implementations**, in the order the proxy ran them: FiatToken v1, v2, v2.1 and
v2.2. -/
inductive UsdcVersion
  | v1
  | v2
  | v21
  | v22
  deriving DecidableEq, Repr

/-- **The codes the implementation side supplies**: the runtime bytes of each implementation, and
v2.2's linked `SignatureChecker` library with the address it is linked at. Parameters, not lifts:
WSL's byte-identity rows supply them. -/
structure UsdcCodes where
  /-- FiatToken v1's runtime. -/
  v1 : ByteArray
  /-- FiatToken v2's runtime. -/
  v2 : ByteArray
  /-- FiatToken v2.1's runtime. -/
  v21 : ByteArray
  /-- FiatToken v2.2's runtime, as linked. -/
  v22 : ByteArray
  /-- The `SignatureChecker` library's runtime. -/
  lib : ByteArray
  /-- The address v2.2 is linked to the library at (on mainnet, `usdcSignatureChecker`). -/
  libAddr : Address

/-- The runtime of implementation `I`. -/
def UsdcCodes.code (codes : UsdcCodes) : UsdcVersion → ByteArray
  | .v1 => codes.v1
  | .v2 => codes.v2
  | .v21 => codes.v21
  | .v22 => codes.v22

/-- **USDC's balances as v1 to v2.1 read them**: the whole word of the account in the mapping at
slot 9 (`usdcWord`). -/
def usdcRawToken : Token where
  addr := usdc
  addr_ne_zero := by decide +kernel
  reads := [usdc]
  balance := usdcWord
  balance_lt _ _ := U256.toNat_lt _
  balance_local w w' same := by
    funext a
    unfold usdcWord usdcWordAt storageWord State.getStorage
    rw [same usdc (List.mem_singleton_self _)]

/-- **USDC's balances as implementation `I` reads them**: the whole word for v1 to v2.1; the low
255 bits for v2.2, whose top bit is the blacklist flag (`usdcToken`). -/
def usdcTokenOf : UsdcVersion → Token
  | .v22 => usdcToken
  | _ => usdcRawToken

/-- Sanity: v2.2's reader is the headline's `usdcToken`. -/
theorem usdcTokenOf_v22 : usdcTokenOf .v22 = usdcToken := rfl

/-- Sanity: v2.1's reader is the raw word. -/
theorem usdcTokenOf_v21_balance (w : World) (a : Address) :
    (usdcTokenOf .v21).balance w a = usdcWord w a := rfl

/-! ## 2. The fork scope -/

/-- **The forks USDC's route crosses**: mainnet's records from Byzantium (the seed's block,
6,307,509) through Cancun (the fork of the manager's creation), in activation order. Mainnet runs
Petersburg, not Constantinople, from the Constantinople block. -/
def usdcForks : List Fork :=
  [.byzantium, .petersburg, .istanbul, .muirGlacier, .berlin, .london, .arrowGlacier, .grayGlacier,
    .paris, .shanghai, .cancun]

/-- **A fork in USDC's scope.** A thin wrapper, kept so that it can be unified with the history
side's fork-scope predicate (branch `claude/v4-usdc-hist`, `mainnetHistoryForks`). -/
def UsdcForkScope (f : Fork) : Prop := f ∈ usdcForks

/-! ## 3. A frame of an implementation in USDC's storage -/

/-- **A frame running implementation `I` in USDC's storage, under `fork`**, whatever its exit.

1. It runs as USDC: its recipient (whose storage it acts on) is `usdc`.
2. Its code is implementation `I`'s, as `codes` gives it.
3. Its block runs under `fork`.
4. It is entered fresh (`Frame.Running.Entered`).
5. For v2.2: where it starts, the account at the library's address holds the library's code. -/
structure UsdcRuns (codes : UsdcCodes) (I : UsdcVersion) (fork : Fork) (F : Frame.Run.Node) :
    Prop where
  runsAs : RunsAs usdc F.start.context = true
  code : F.start.context.code = codes.code I
  fork : F.start.context.block.fork = fork
  entered : F.start.Entered
  library : I = .v22 → F.start.state.world.state.getCode codes.libAddr = codes.lib

/-- **A committed frame running implementation `I` in USDC's storage, under `fork`**: it runs as
in `UsdcRuns`, and it finishes (`Frame.rawFinished`), so its exit world is the one its caller
resumes in. A `Frame.Run.Node` carries its own complete run, so the frame is a genuine execution
of the semantics. -/
structure UsdcFrame (codes : UsdcCodes) (I : UsdcVersion) (fork : Fork) (F : Frame.Run.Node) :
    Prop extends UsdcRuns codes I fork F where
  committed : Frame.rawFinished F.exit = true

/-! ## 4. What a frame's start must satisfy -/

/-- USDC's three strings, by slot: `name` (4), `symbol` (5) and `currency` (7). -/
def usdcStringSlots : List Nat := [4, 5, 7]

/-- **A well-formed storage string word**, as Solidity's decoder accepts it (else it panics with
code `0x22`). Short form: the word is even and its low byte, twice the length, is below 64
(length at most 31). Long form: the word is odd and the length, half the word, is at least 32. -/
def StringWordOk (x : Nat) : Prop :=
  (x % 2 = 0 ∧ x % 256 < 64) ∨ (x % 2 = 1 ∧ 64 ≤ x)

/-- **The words a long string's bytes take**, from the hash of its slot: none for the short form;
for the long form, the length (half the word) in 32-byte words, rounded up. -/
def tailWords (x : Nat) : Nat := if x % 2 = 1 then (x / 2 + 31) / 32 else 0

/-- **USDC is well-formed for its initializers**, in a world.

1. The `initialized` flag (the byte above the master minter in slot 8) is set, so v1's
   `initialize`, which writes every role and every string, stops at its guard.
2. `name` (slot 4) is a well-formed string word. v2's `initializeV2` hashes it into the domain
   separator; v2.2 hashes it into every permit's and authorization's domain.
3. `symbol` (slot 5) is a well-formed string word. v2.2's `initializeV2_2` overwrites it, clearing
   the old bytes by the old length.
4. `currency` (slot 7) is a well-formed string word. -/
def UsdcFrameWellFormed (w : World) : Prop :=
  sload usdc w 8 / 2 ^ 160 % 2 ^ 8 ≠ 0 ∧ StringWordOk (sload usdc w 4) ∧
    StringWordOk (sload usdc w 5) ∧ StringWordOk (sload usdc w 7)

/-! ## 5. Storage separation, local to the frame -/

/-- **Hashed slots kept apart**, for a contract whose plain slots are `0` to `plain - 1`: each
slot is named by the bytes hashed and an offset from the hash. Two names of the same slot are the
same name, and no named slot is a plain one. The offset form of `PosmPreApart`, with offsets per
name rather than one shared list. -/
def SlotRefsApart (plain : Nat) (refs : List (Bytes × Nat)) : Prop :=
  (∀ x ∈ refs, ∀ y ∈ refs, hashSlot x.1 x.2 = hashSlot y.1 y.2 → x = y) ∧
    ∀ x ∈ refs, ∀ n < plain, hashSlot x.1 x.2 ≠ n

/-- **The words of USDC's long strings**, in a world: for each string slot `p`, the slots at
offsets `0` to `tailWords − 1` from the hash of `p` (named by `wordOf p` and the offset). -/
def usdcStringTails (w : World) : List (Bytes × Nat) :=
  usdcStringSlots.flatMap fun p => (List.range (tailWords (sload usdc w p))).map fun i => (wordOf p, i)

/-- **The hashed slots a frame touches**, by name.

1. Everything USDC's code hashed in what the frame did (`hashedBy usdc (did F.run)`: its own steps
   and those of the library frames it delegate-called), each at offset `0`. Every mapping entry of
   USDC is one word at the hash; the allowance's nested mapping contributes both its preimages.
2. The words of the long strings where the frame starts.
3. And where it exits. -/
def usdcFrameRefs (F : Frame.Run.Node) : List (Bytes × Nat) :=
  (hashedBy usdc (did F.run)).map (·, 0) ++ usdcStringTails F.start.state.world ++
    (exitWorld? F.exit).toList.flatMap usdcStringTails

/-- **USDC's storage separation for one frame**, with the words `watched` a statement reads: the
frame's own hashed slots (`usdcFrameRefs`) and the watched ones are kept apart and clear of USDC's
19 plain slots (`SlotRefsApart`). Deterministic and local: only what the frame hashed, the string
words it can reach, and what the statement watches. -/
def UsdcFrameApart (F : Frame.Run.Node) (watched : List (Bytes × Nat)) : Prop :=
  SlotRefsApart usdcPlainSlots (usdcFrameRefs F ++ watched)

/-! ## 6. The signature checks -/

/-- The address of the `ecrecover` precompile. -/
def ecrecoverAddr : Address := 1

/-- `isValidSignature(bytes32,bytes)`, ERC-1271's query. -/
def selIsValidSignature : Nat := selector "isValidSignature(bytes32,bytes)"

/-- **ERC-1271's magic word**: the query's selector, left-aligned in a word (`bytes32(selector)`). -/
def magic1271 : Nat := selIsValidSignature * 2 ^ 224

/-- **An `ecrecover` inside `F` recovered `a`**, with `a ≠ 0`.

1. A call made in `F`'s run (at any depth, kept or not), from a frame running as USDC,
2. runs the `ecrecover` precompile's code,
3. succeeds and returns exactly `a`'s word (32 bytes, the address in the low 20),
4. and `a` is not zero (FiatToken's `ECRecover.recover` refuses the zero signer). -/
def RecoveredTo (F : Frame.Run.Node) (a : Address) : Prop :=
  ∃ c ∈ Frame.Run.calls F.run, RunsAs usdc c.site.node.start.context = true ∧
    c.child.message.codeAddress = some ecrecoverAddr ∧
    (∃ gas sg w sub trail, c.result = .ok (.success (addrWord a) gas sg w sub trail)) ∧ a ≠ 0

/-- **`a` approved by ERC-1271 inside `F`**, by v2.2's `SignatureChecker` convention.

1. A call made in `F`'s run (at any depth, kept or not), from a frame running as USDC,
2. is a static call (`STATICCALL`: a `call`, static) to `a`,
3. selecting `isValidSignature(bytes32,bytes)`,
4. succeeds, returns at least 32 bytes, and its first word is the magic word. -/
def Approved1271 (F : Frame.Run.Node) (a : Address) : Prop :=
  ∃ c ∈ Frame.Run.calls F.run, RunsAs usdc c.site.node.start.context = true ∧
    c.child.message.kind = .call ∧ c.child.message.context.isStatic = true ∧
    c.child.message.context.recipient = a ∧
    calldataSelector c.child.message.context.calldata = selIsValidSignature ∧
    ∃ out gas sg w sub trail, c.result = .ok (.success out gas sg w sub trail) ∧
      32 ≤ out.length ∧ replyWord out 0 = magic1271

/-! ## 7. The implementation side's statements -/

/-- **(A) An allowance from `owner` appears only by `owner`'s act**, for implementation `I`.

For every fork in scope and every committed frame `F` running `I` in USDC's storage, well-formed
where it starts, and every spender, with the two words of that allowance kept apart from the
frame's own: if the allowance is zero where `F` starts and not zero where it exits, then `owner` is
`F`'s caller, or an `ecrecover` in `F` recovered `owner`, or `owner` approved by ERC-1271 in `F`.

The owner is fixed (the history side uses the manager); each spender is taken on its own, so no
two allowances need be apart at once. A decrease (`transferFrom`) and every write to another word
fall outside the premises, so they are allowed. -/
def UsdcAllowanceFrame (codes : UsdcCodes) (I : UsdcVersion) (owner : Address) : Prop :=
  ∀ fork F, UsdcForkScope fork → UsdcFrame codes I fork F →
    UsdcFrameWellFormed F.start.state.world → ∀ spender : Address,
    UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)] →
    usdcBook.allowance F.start.state.world owner spender = 0 →
    ∀ w, exitWorld? F.exit = some w → usdcBook.allowance w owner spender ≠ 0 →
      owner = F.start.context.caller ∨ RecoveredTo F owner ∨ Approved1271 F owner

/-- **(B) The balances stay within the total supply**, for implementation `I`.

For every fork in scope and every committed frame `F` running `I` in USDC's storage, well-formed
where it starts, with each account's balance word kept apart from the frame's own (each account on
its own): if `I`'s balances are within the total supply (slot 11) where `F` starts, they are within
it where `F` exits. No other start premise: every implementation's `mint` and `transfer` check
their sums (SafeMath, and v2.2's `_setBalance` bound). -/
def UsdcLedgerFrame (codes : UsdcCodes) (I : UsdcVersion) : Prop :=
  ∀ fork F, UsdcForkScope fork → UsdcFrame codes I fork F →
    UsdcFrameWellFormed F.start.state.world →
    (∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)]) →
    BalancesWithin (usdcTokenOf I) F.start.state.world (sload usdc F.start.state.world 11) →
    ∀ w, exitWorld? F.exit = some w → BalancesWithin (usdcTokenOf I) w (sload usdc w 11)

/-- **(C) The cutover to v2.2 keeps the balances within a cap.** Balances within `s` by v2.1's
reader (the raw word) are within `s` by v2.2's (the low 255 bits). No supply bound: each masked
balance is at most the raw one, over the same holders (WSL, 2026-12-12). -/
def UsdcCutover : Prop :=
  ∀ (w : World) (s : Nat), BalancesWithin (usdcTokenOf .v21) w s → BalancesWithin (usdcTokenOf .v22) w s

/-- **(D) Implementation `I` delegates only to the library, and never self-destructs.** For every
fork in scope and every frame entered fresh running `I`, in any storage context (USDC's through
the proxy, or the implementation's own address when it is called directly), whatever its exit, at
every step of its own spine:

1. it is not `SELFDESTRUCT`;
2. a message instruction is `CALL` or `STATICCALL`, or, for v2.2 only, a `DELEGATECALL` whose
   target operand is the library's address (no `CALLCODE`, no creation).

No library-state premise: the literal target is decided by the operand alone, so the guard that
establishes the library's persistence does not assume it. The history side combines this operand
fact with the call's route resolution and `MemberCodes`. -/
def UsdcDelegatesOnly (codes : UsdcCodes) (I : UsdcVersion) : Prop :=
  ∀ fork (F : Frame.Run.Node), UsdcForkScope fork → F.start.context.block.fork = fork →
    F.start.context.code = codes.code I → F.start.Entered → ∀ x ∈ Frame.Run.spine F.run,
    x.start.getOp ≠ some (.halt .selfdestruct) ∧
    ∀ m : MessageOp, x.start.getOp = some (.next (.message m)) →
      m = .call ∨ m = .staticcall ∨
        (I = .v22 ∧ m = .delegatecall ∧
          ∃ gas rest, x.start.state.machine.stack = gas :: codes.libAddr.toU256 :: rest)

/-- **(D) The library never self-destructs and delegates nowhere.** For every frame running the
library's code, entered fresh under a fork in scope, in any storage context (its own address's,
or USDC's when v2.2 delegate-calls it), at every step of its own spine: it is not `SELFDESTRUCT`,
a message instruction is `CALL` or `STATICCALL`, and it is not `SSTORE` (so it writes no storage,
whichever account's it runs in). That the account at the library's address
keeps its code is the history side's, from this (no frame running as that address
self-destructs). -/
def LibraryPersists (codes : UsdcCodes) : Prop :=
  ∀ fork (F : Frame.Run.Node), UsdcForkScope fork → F.start.context.block.fork = fork →
    F.start.context.code = codes.lib → F.start.Entered → ∀ x ∈ Frame.Run.spine F.run,
      x.start.getOp ≠ some (.halt .selfdestruct) ∧
      (∀ m : MessageOp, x.start.getOp = some (.next (.message m)) → m = .call ∨ m = .staticcall) ∧
      ¬ Blanc.Lift.IsSStoreNode x

/-- **(E) A frame keeps USDC well-formed and leaves the proxy's slots alone**, for implementation
`I`. For every fork in scope and every committed frame running `I` in USDC's storage, well-formed
where it starts, with the proxy's two named slots kept apart from the frame's own: where it exits
USDC is well-formed, and the proxy's implementation and admin slots hold what they held.

Proposed in addition to the request (draft 2): the history side carries well-formedness from the
seed only if each frame keeps it, and its proxy-dispatch argument needs that no implementation
frame writes the proxy's slots. -/
def UsdcFrameKeeps (codes : UsdcCodes) (I : UsdcVersion) : Prop :=
  ∀ fork F, UsdcForkScope fork → UsdcFrame codes I fork F →
    UsdcFrameWellFormed F.start.state.world →
    UsdcFrameApart F [(usdcImplSlotName, 0), (usdcAdminSlotName, 0)] →
    ∀ w, exitWorld? F.exit = some w → UsdcFrameWellFormed w ∧
      sload usdc w usdcImplSlot = sload usdc F.start.state.world usdcImplSlot ∧
      sload usdc w usdcAdminSlot = sload usdc F.start.state.world usdcAdminSlot

/-- **(E′) A frame's own steps never store to the proxy's two slots**, for implementation `I`.
For every fork in scope and every frame running `I` in USDC's storage (`UsdcRuns`: committed or not,
since a frame that later reverts can still be re-entered mid-run), well-formed where it starts,
with the proxy's two named slots kept apart from the frame's own: no step of the frame's
own spine is an `SSTORE` whose key is the implementation slot or the admin slot. Calls the frame
makes are not covered here; the history side's point-level carry covers each nested frame by
its own code. Agreed with WSL on 2026-12-11 (the proxy guard depends on the implementation word
at every proxy frame start, including re-entrant ones, which the start-to-exit form (E) does not
give). -/
def UsdcSlotsUntouched (codes : UsdcCodes) (I : UsdcVersion) : Prop :=
  ∀ fork F, UsdcForkScope fork → UsdcRuns codes I fork F →
    UsdcFrameWellFormed F.start.state.world →
    UsdcFrameApart F [(usdcImplSlotName, 0), (usdcAdminSlotName, 0)] →
    ∀ x ∈ Frame.Run.spine F.run, Blanc.Lift.IsSStoreNode x →
      Blanc.Lift.SStoreKey x ≠ usdcImplSlot.toU256 ∧ Blanc.Lift.SStoreKey x ≠ usdcAdminSlot.toU256

/-- **(E″) Each of a frame's own stores keeps USDC well-formed**, for implementation `I`. For
every fork in scope and every frame running `I` in USDC's storage (committed or not), well-formed
where it starts, with the proxy's two named slots kept apart from the frame's own: a successful
`SSTORE` on the frame's own spine, from a well-formed world, leaves a well-formed world. Agreed with
WSL on 2026-12-11: well-formedness is needed at inner frame starts (re-entry while an
implementation frame is mid-run), which the start-to-exit form (E) does not give; (E) follows from
this and the history side's carry. -/
def UsdcStoresKeepWellFormed (codes : UsdcCodes) (I : UsdcVersion) : Prop :=
  ∀ fork F, UsdcForkScope fork → UsdcRuns codes I fork F →
    UsdcFrameWellFormed F.start.state.world →
    UsdcFrameApart F [(usdcImplSlotName, 0), (usdcAdminSlotName, 0)] →
    ∀ x ∈ Frame.Run.spine F.run, Blanc.Lift.IsSStoreNode x →
      UsdcFrameWellFormed x.start.state.world →
      ∀ y, x.parentNext = some y → UsdcFrameWellFormed y.start.state.world

end Blanc.V4.Usdc

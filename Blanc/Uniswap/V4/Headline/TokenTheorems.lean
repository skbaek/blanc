import Blanc.Chain.StorageWord
import Blanc.Uniswap.V4.Headline.WithdrawalCall

/-!
# What is owed for WETH and USDC: two statements (a first draft for the user's review)

The withdrawal statements ask of each token of the pool that it behaves (`TokenBehaves`): its
accounts hold code and are apart from the two contracts (`BookReadsApart`), it keeps the seven
rules, the manager holds less than `2^127` of it where the removal starts, and it pays out. A
reader settles that by a theorem about the token. This file states that theorem for
WETH and for USDC, so that the reader's derivation (Plans
`reports/v4-withdrawal-situated-test-20261207.md`) rests on fixed text.

**Statements only, and a first draft.** Neither is proved, and neither has been checked against
the token's bytecode; the lists of premises are what I expect the proofs to need. The token's code
is a parameter of each, which the walk of the token delivers; for WETH so is the gas each
`transfer` needs. For USDC the gas is stated as two numerals (`UsdcPaymentChosen`, drafted
2026-12-11 for the user's review).

## Which call they are about

Each concludes `TokenBehaves` for **any call tried in the next transaction of a block in
progress, not made inside a use of the token** (`TriedOutside`), at any call depth the token's
`transfer` can run at. So one theorem serves a withdrawal sent as a transaction (the transaction's
own call is one of the calls tried, `ownCall_tried`, and nothing runs before it), a withdrawal
made by a call, and one made through `ALMProxy` (the position manager's call there is found among
the calls tried, by the definition of `callsTried`). The Safe statement
(`v4_withdraws_through_safe`) was parked by the user on 2026-12-11; nothing here is owed for it.
The withdrawal statement's transaction is determined (`Lp.withdrawalTx`); these statements range
over any transaction the block admits next, so they cover it.

## What the second review changed (2026-12-10, points 6 and 7)

Both statements were false as first drafted, and the USDC statement had two more defects.

* **A call made inside a use of the token is left out** (`TriedOutside`). The rules are checked
  over the call with no use of the token recorded at its start. Take the call to be the USDC
  proxy's delegate call into its implementation during the manager's own `transfer`: a delegate
  call opens no use, so the manager's balance falls inside it with no use recorded, and rule 2
  fails. For WETH, take the call by which `withdraw` pays its caller, with the caller at the
  manager's address: the debit came before the call. Both are now excluded: no frame that runs as
  the token is in progress where the call is made. That is every call the withdrawal statements'
  users make.
* **USDC's library is read** (`UsdcRead`, part 4). The implementation reaches `SignatureChecker`
  at `0x800C32EaA2a6c93cF4CB51794450ED77fBfbB172` by delegate call, so that code runs as USDC and
  bears on whether an allowance can arise without the owner's signature. Its bytes are a third
  code parameter.
* **The premise on USDC's wiring is replaced by the admin's conduct** (`UsdcAdminSilent`). The
  draft asked that each call running as USDC that starts wired as read ends so. The proxy's
  `upgradeToAndCall` installs an implementation and then calls it, so other code could run as USDC
  and put the slot back before the call returns: the two ends agree and the code that ran was not
  the code read. Now the proxy's admin has no code at the end of block `freshAt` and its nonce is
  the same where the call starts, so it has sent nothing and set no delegation, and only the admin
  can change the implementation.
* **What is still asked of USDC's other roles** (`UsdcRolesSilent`): that the pauser sends no
  `pause()`, the blacklister no `blacklist` of the manager or the recipient, and no minter a
  `mint` that would take the supply to `2^127`. The decision named the wiring only. Without this
  part the statement is false when the pauser pauses. It was first phrased by the two ends of a
  call (`UsdcKeptUsable`); rule 17 asks for what each role sends, so the headline now asks that
  (drafted 2026-12-11), and the outcome form stays as what the sends form is to be proved to give
  (`usdc_sends_keep_usable`).
* **USDC is read initialized at version 3** (`UsdcInitialized`, drafted 2026-12-11). Below
  version 3 one of the implementation's initializers can run, and `initialize` hands every role
  to its caller; at version 3 each of the four stops at its guard.

## The code is named by its bytes

Each statement takes the token's code as a parameter and asks that the code at the token's address
is those bytes at the end of block `freshAt` (`CodeAtBlockEnd`). An account proof shows the hash
of the code at an address; the theorem is owed for the bytes that have that hash, which anyone can
fetch and hash. A premise that named the hash alone would give a proof nothing: in Lean, other
bytes with the same hash cannot be ruled out. The bytes enter the tree with each token's walk.

## What was read from the chain (2026-12-07, block 26,577,483, public endpoints)

* WETH (`0xC02a…6Cc2`): the hash of its code (the WETH9 runtime),
  `0xd0a06b12ac47863b5c7be4185c2deaad1c61557033f56c7d4ea74429cbb25e23`; `balanceOf` of one holder
  equals the storage word at the mapping slot with base 3. The allowance base 4 follows from the
  source's layout and was not checked against a live allowance.
* USDC (`0xA0b8…eB48`): the hash of the proxy's code,
  `0xd80d4b7c890cb9d6a4893e6b52bc34b56b25335cb13716e0d1d31383e6b41505`; its implementation slot
  holds `0x4350…02dd` and its admin slot `0x807a…95d2`; the hash of the implementation's code
  (FiatToken v2.2), `0xcdfb7d322961af3acae7a8f7ee8b69c205b36f576cc5b077f170c7eb8ecbe3ea`;
  `balanceOf` of one holder equals the word at the mapping slot with base 9; `totalSupply` equals
  slot 11, so the allowances are at base 10; slot 1 holds the pauser, with the paused flag clear.
* USDC's admin has no code and nonce 3, both now and at the end of block 21,688,329 (the block
  the manager is read fresh at); the implementation slot is the same at both.
* At the end of block 21,688,329 (Plans `application/usdc-lift-a-20261211/report.md`, read from
  two providers and authenticated by account proofs): the three codes, whose bytes are now in the
  tree as `Blanc.Lift.Usdc.Proxy.code` (2,186 bytes), `Blanc.Lift.Usdc.Impl.code` (23,464 bytes,
  the hash above) and `Blanc.Lift.Usdc.Lib.code` (the `SignatureChecker` library, 1,741 bytes,
  hash `0x76cfc2ce63b1f05cb58ae553090665c2aabf2e13cf8a0e6da755c096fc5295dd`), each in the
  `Cert.lean` of `Blanc/Lift/Usdc/Proxy`, `Impl` and `Lib`.
* Not yet read: slots 8 and 18 at block 21,688,329 (`UsdcInitialized`), and USDC's whole storage
  there (`usdc_books_as_read`).

## Their accounts hold code and are apart from the two contracts (`BookReadsApart`)

Part 1 of `TokenBehaves`, added on 2026-12-11 with the user's approval: the token's address and
each account its balances and allowances are read from hold code at the end of the latest block
that is not an EIP-7702 delegation, and none is the manager or the position manager. A reader
settles it by reading the code there. For both tokens the only such account is the token's
address (`wethBook`, `usdcBook`: `reads` and `allowanceReads` are that address alone; for USDC
the proxy, not the implementation or the library). Each theorem is expected to give it without a
premise of its own: the address is apart from the two contracts by its value; the code at the end
of block `freshAt` is the code parameter (`CodeAtBlockEnd`), which is not empty and not a
delegation once the bytes are in the tree; and code once installed stays under the manager's forks
(Cancun and later), so it is the code at the end of the latest block too.

## What each theorem takes

* **Read**: the token's code at the end of block `freshAt`; for USDC also its library's code, how
  it is wired, and that it is initialized at version 3.
* **From the token's creation** (`NoAllowanceAt`, `BalancesWithin`): at the end of block `freshAt`
  the token records no allowance from the manager, and its recorded balances are covered (WETH: by
  the ether it holds; USDC: by its total supply). One ranges over every spender and the other over
  every holder, so no bounded read shows either. The user decided on 2026-12-10 that, for USDC,
  both halves are proved inside this goal, not assumed (Plans
  `master/intent/uniswap-v4-wsl-resume-20261211.md`, decision 3: "Take up follow-up 3", the
  goal's follow-up "No approval at creation, proved", Plans `goals/blanc-uniswap-line-v1.md`,
  section 8, follow-up 3, with the second half added to it: without it a token's theorem ranges
  over starting states in which a balance is so large that a credit wraps around or the manager
  holds more than `2^127`). The route is open, and the user's to choose: a proof from one reading
  of USDC's whole storage at the end of block `freshAt` (`usdc_books_as_read`, drafted below as
  statement only), or a proof from USDC's creation across every implementation that ran as USDC,
  which is what the 2026-12-10 answer named. For WETH no proof is drafted yet.
* **Conduct**, for USDC (`UsdcConduct`): the proxy's admin sends nothing (`UsdcAdminSilent`), and
  USDC's pauser sends no `pause()`, its blacklister no `blacklist` of the manager or the
  recipient, and no minter a `mint` that would take the supply to `2^127` (`UsdcRolesSilent`).
* **Chosen**: the recipient is not the manager (for USDC, nor the zero address, which USDC
  refuses); the gas allowed the payment; for USDC, one call level for the payment, which its proxy
  uses to reach the implementation. For USDC the gas is one of two numerals, the smaller if the
  recipient already holds USDC where the payment starts (`UsdcPaymentChosen`).
* **Virtually certain**: the token's storage slots are kept apart (`AccountSlotsApart`), the
  manager's hash premise for the token's own storage; for WETH, that the ether in existence fits
  (`EtherFits`), so that no credit of ether wraps around and WETH stays backed.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-! ## 0. What both statements share -/

private def noAllowanceAt (allowance : State → Address → Address → Nat)
    (hist : History) (freshAt : Nat) : Prop :=
  ∀ (kIn : freshAt < hist.runs.length) (spender : Address),
    allowance hist.runs[freshAt].post.state manager spender = 0

/-- **At the end of block `freshAt` the token records no allowance from the manager** to any spender
(rule 1 of the seven). -/
def NoAllowanceAt (B : RuleBook) (hist : History) (freshAt : Nat) : Prop :=
  noAllowanceAt (fun s => B.allowance (stateWorld s)) hist freshAt

private def balancesWithin (balance : Address → Nat) (cap : Nat) : Prop :=
  ∃ holders : Finset Address, (∀ a, a ∉ holders → balance a = 0) ∧ holders.sum balance ≤ cap

/-- **The balances a token records are covered by `cap`** in a world: finitely many accounts hold
a balance, and together they hold at most `cap`. -/
def BalancesWithin (T : Token) (w : World) (cap : Nat) : Prop :=
  balancesWithin (T.balance w) cap

/-- **At the end of block `j` the code at `a` is `code`.** An account proof against the block's
state root shows the hash of the code there; the bytes are checked against that hash. -/
def CodeAtBlockEnd (hist : History) (j : Nat) (a : Address) (code : ByteArray) : Prop :=
  ∃ inHist : j < hist.runs.length, hist.runs[j].post.state.getCode a = code

/-- **`c` is a call tried in the next transaction of the block in progress, not made inside a use
of the token `tok`.**

1. `c` is a call tried in the block's next transaction (`TriedInNext`).
2. No frame that runs as `tok` is in progress where `c` is made (`NoFrameInProgress`). A call made
   by the token's own code, or by code the token called, is left out: part of a use of the token
   happened before it, and the rules cannot be checked over the rest alone.

`c` itself may be a call to the token. -/
def TriedOutside (tok : Address) {hist : History} (landing : BlockInProgress hist)
    (tx : Jaune.Transaction) (admitted : Transaction.Admitted) (execution : TopLevel.Execution)
    (c : CallTried) : Prop :=
  TriedInNext landing tx admitted execution c ∧ NoFrameInProgress tok c

/-! ## 1. WETH -/

/-- WETH's address on mainnet. -/
def weth : Address := 0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2

private def wethBalance (s : State) (a : Address) : Nat :=
  storageWord weth s (hashSlot (mapPre (addrWord a) 3) 0)

/-- **WETH's balances**: `balanceOf`, the mapping at slot 3 of its storage. -/
def wethToken : Token where
  addr := weth
  addr_ne_zero := by decide +kernel
  reads := [weth]
  balance w := wethBalance w.state
  balance_lt _ _ := U256.toNat_lt _
  balance_local w w' same := by
    funext a
    unfold wethBalance storageWord State.getStorage
    rw [same weth (List.mem_singleton_self _)]

private def wethAllowance (s : State) (owner spender : Address) : Nat :=
  storageWord weth s
    (hashSlot (mapPre (addrWord spender) (hashSlot (mapPre (addrWord owner) 4) 0)) 0)

/-- **WETH with its allowances**: `allowance`, the mapping of mappings at slot 4. -/
def wethBook : RuleBook where
  token := wethToken
  allowanceReads := [weth]
  allowance w := wethAllowance w.state
  allowance_local w w' same := by
    funext owner spender
    unfold wethAllowance storageWord State.getStorage
    rw [same weth (List.mem_singleton_self _)]

/-- The number of WETH's plain storage slots: its name, symbol and decimals, and the bases of its
two mappings (slots 0 to 4). -/
def wethPlainSlots : Nat := 5

/-- **At the end of block `freshAt` WETH's balances are covered by the ether it holds.** From WETH's
creation: it credits a balance only against ether it receives. -/
def WethBackedAt (hist : History) (freshAt : Nat) : Prop :=
  ∀ kIn : freshAt < hist.runs.length,
    let state := hist.runs[freshAt].post.state
    balancesWithin (wethBalance state) (state.get weth).balance.toNat

/-- **What the WETH statement takes about WETH and the chain.**

1. At the end of block `freshAt` WETH's code is `code`. Read.
2. There it records no allowance from the manager. From its creation.
3. There its balances are covered by the ether it holds. From its creation.
4. The ether in existence fits in the manager's numbers: no credit of ether wraps around from
   block `freshAt` on, and where the transaction starts less than `2^127` wei exist. Virtually
   certain. With part 3 it keeps WETH's balances covered, so the manager holds less than `2^127`
   of it. -/
def WethGiven (code : ByteArray) (hist : History) (freshAt : Nat) (landing : BlockInProgress hist) :
    Prop :=
  CodeAtBlockEnd hist freshAt weth code ∧ noAllowanceAt wethAllowance hist freshAt ∧
    WethBackedAt hist freshAt ∧ EtherFits hist freshAt landing

/-- **WETH's storage slots are kept apart**, for a payment to `r`: what the code at WETH's address
hashed in the history and in `run`, with the words that hold the manager's balance, `r`'s balance,
and the manager's allowance to any spender (`AccountSlotsApart`). A token keeps each balance and
each allowance at a slot it computes by hashing; if two of those slots met, a change to one
account's word would change another's. How it is settled: virtually certain, as the manager's own
hash premise is.

It is asked for every spender, because rule 3 speaks of every allowance from the manager. Taking
Keccak-256 as random, the chance that some spender's word is met by accident is about `2^-92` for
each hash WETH's code has computed (there are `2^160` spenders), so below `2^-50` even after
`2^40` hashes; making it happen on purpose is a near-collision, about `2^126` hash computations. -/
def WethSlotsApart (hist : History) (run : List Item) (r : Address) : Prop :=
  ∀ spender : Address,
    AccountSlotsApart weth wethPlainSlots hist run
      [mapPre (addrWord manager) 3, mapPre (addrWord r) 3, mapPre (addrWord manager) 4,
        mapPre (addrWord spender) (hashSlot (mapPre (addrWord manager) 4) 0)]

/-- **Owed, statement only: WETH behaves.** In every history under the manager's forks, given
what is taken about WETH at the end of block `freshAt`: for any call tried in the next transaction
of a block in progress and not made inside a use of WETH, a recipient other than the manager, at
least `gas` gas for each payment and any call depth, WETH keeps the seven rules from block `freshAt` up to the call and inside it,
the manager holds less than `2^127` of it where the removal starts, and it pays out; and WETH's
account holds code and is apart from the two contracts (`BookReadsApart`), which is expected from
part 1 of `WethGiven` alone, as the header says. Nothing is asked of anyone's conduct: WETH's code
cannot be changed or stopped.

1. `UnderManagerForks`. Read.
2. `WethGiven`: WETH's code as read, what is taken from its creation, and that the ether in
   existence fits.
3. `TriedOutside`: `c` is a call tried in the block's next transaction, not made inside a use of
   WETH. It names the call.
4. `WethSlotsApart`: WETH's hash premise, over the history, the block so far and everything the
   transaction tried. Virtually certain.
5. The recipient is not the manager. Chosen.
6. Each payment is allowed at least `gas` gas. Chosen.
7. Then WETH behaves for that call (`TokenBehaves`), at any call depth: its `transfer` calls
   nothing. Its first part (`BookReadsApart`) is expected from part 1 of premise 2.

`code` is the WETH9 runtime (its hash is in this file's header), and `gas` what its `transfer`
needs; both are parameters until a walk of WETH delivers them. -/
def weth_behaves (code : ByteArray) (gas : Nat) : Prop :=
  ∀ -- The chain so far, and the block at whose end WETH and the manager are read.
    (hist : History) (freshAt : Nat)
    -- The block in progress, its next transaction, the run of that transaction's call, and a
    -- call tried in it.
    (landing : BlockInProgress hist) (tx : Jaune.Transaction) (admitted : Transaction.Admitted)
    (execution : TopLevel.Execution) (c : CallTried)
    -- The recipient, the gas allowed each payment, and the call depth left to it.
    (r : Address) (payGas depth : Nat),
    UnderManagerForks hist → WethGiven code hist freshAt landing →
    TriedOutside weth landing tx admitted execution c →
    WethSlotsApart hist (didSoFar landing ++ [allTried execution]) r →
    r ≠ manager → gas ≤ payGas →
    TokenBehaves wethBook hist freshAt landing c r payGas depth

/-! ## 2. USDC -/

/-- USDC's address on mainnet: the proxy that holds its storage. -/
def usdc : Address := 0xA0b86991c6218b36c1d19D4a2e9Eb0cE3606eB48

/-- The implementation the proxy runs (FiatToken v2.2). -/
def usdcImpl : Address := 0x43506849D7C04F9138D1A2050bbF3A0c054402dd

/-- The proxy's admin: the one account that can change the implementation. -/
def usdcAdmin : Address := 0x807a96288A1A408dBC13DE2b1d087d10356395d2

/-- The `SignatureChecker` library the implementation is linked to (Sourcify's compilation record
of FiatToken v2.2). The implementation reaches it by delegate call, so its code runs as USDC. -/
def usdcSignatureChecker : Address := 0x800C32EaA2a6c93cF4CB51794450ED77fBfbB172

/-- What the proxy hashes, at compile time, for the slot of its implementation. -/
def usdcImplSlotName : Bytes := asciiBytes "org.zeppelinos.proxy.implementation"

/-- What the proxy hashes, at compile time, for the slot of its admin. -/
def usdcAdminSlotName : Bytes := asciiBytes "org.zeppelinos.proxy.admin"

/-- The proxy's storage slot for its implementation: the hash of `usdcImplSlotName`. -/
def usdcImplSlot : Nat := 0x7050c9e0f4ca769c69bd3a8ef740bc37934f8e2c036e5a723fd8ee048ed3f8c3

/-- The proxy's storage slot for its admin: the hash of `usdcAdminSlotName`. -/
def usdcAdminSlot : Nat := 0x10d6a54a4754c8869d6886b5f5d7fbfa5b4522237ea5c60d11bc4e7a1ff9390b

#guard keccakN usdcImplSlotName = usdcImplSlot
#guard keccakN usdcAdminSlotName = usdcAdminSlot

/-- The number of USDC's plain storage slots (slots 0 to 18 of FiatToken v2.2's layout, from its
source; the proof is to check it against the bytecode). -/
def usdcPlainSlots : Nat := 19

/-- **The word USDC keeps for an account**: its balance in the low 255 bits and its blacklist
flag in the top bit (the mapping at slot 9). -/
def usdcWordAt (s : State) (a : Address) : Nat :=
  storageWord usdc s (hashSlot (mapPre (addrWord a) 9) 0)

/-- USDC's account word during execution. -/
def usdcWord (w : World) (a : Address) : Nat := usdcWordAt w.state a

private def usdcBalance (s : State) (a : Address) : Nat :=
  usdcWordAt s a % 2 ^ 255

/-- **USDC's balances**: the low 255 bits of the account's word. -/
def usdcToken : Token where
  addr := usdc
  addr_ne_zero := by decide +kernel
  reads := [usdc]
  balance w := usdcBalance w.state
  balance_lt _ _ := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 255))
    (Nat.pow_le_pow_right (by decide) (by decide))
  balance_local w w' same := by
    funext a
    unfold usdcBalance usdcWordAt storageWord State.getStorage
    rw [same usdc (List.mem_singleton_self _)]

/-- **What is hashed for the slot of the allowance `owner` has given `spender`** in USDC (the
mapping of mappings at slot 10). `usdcBook.allowance` reads the word at its hash. -/
def usdcAllowancePre (owner spender : Address) : Bytes :=
  mapPre (addrWord spender) (hashSlot (mapPre (addrWord owner) 10) 0)

private def usdcAllowance (s : State) (owner spender : Address) : Nat :=
  storageWord usdc s (hashSlot (usdcAllowancePre owner spender) 0)

/-- **USDC with its allowances**: the mapping of mappings at slot 10. -/
def usdcBook : RuleBook where
  token := usdcToken
  allowanceReads := [usdc]
  allowance w := usdcAllowance w.state
  allowance_local w w' same := by
    funext owner spender
    unfold usdcAllowance storageWord State.getStorage
    rw [same usdc (List.mem_singleton_self _)]

/-- **USDC is wired as read**: the proxy's implementation is the named one, and its admin the
named one. -/
def UsdcWiredAt (s : State) : Prop :=
  storageWord usdc s usdcImplSlot = usdcImpl.toNat ∧ storageWord usdc s usdcAdminSlot = usdcAdmin.toNat

/-- USDC's wiring during execution. -/
def UsdcWired (w : World) : Prop := UsdcWiredAt w.state

/-- **USDC is initialized at version 3**: the `initialized` flag (the byte beside the master
minter in slot 8) is set, and `_initializedVersion` (the low byte of slot 18) is 3. Each of the
implementation's four initializers stops at its guard: `initialize` asks that the flag be clear,
`initializeV2` that the version be 0, `initializeV2_1` that it be 1, and `initializeV2_2` that it
be 2. -/
def UsdcInitializedAt (s : State) : Prop :=
  storageWord usdc s 8 / 2 ^ 160 % 2 ^ 8 ≠ 0 ∧ storageWord usdc s 18 % 2 ^ 8 = 3

/-- USDC's initialization status during execution. -/
def UsdcInitialized (w : World) : Prop := UsdcInitializedAt w.state

private abbrev usdcOpen (pauseWord managerWord recipientWord : Nat) : Prop :=
  pauseWord / 2 ^ 160 % 2 ^ 8 = 0 ∧ managerWord < 2 ^ 255 ∧ recipientWord < 2 ^ 255

/-- **USDC is open to the manager and to `r`**: it is not paused (the flag beside the pauser in
slot 1), and neither account is blacklisted. -/
def UsdcOpenAt (s : State) (r : Address) : Prop :=
  usdcOpen (storageWord usdc s 1) (usdcWordAt s manager) (usdcWordAt s r)

/-- USDC's availability during execution. -/
def UsdcOpen (w : World) (r : Address) : Prop :=
  usdcOpen (sload usdc w 1) (usdcWord w manager) (usdcWord w r)

private abbrev usdcUsable (openForPayment : Prop) (supply : Nat) : Prop :=
  openForPayment ∧ supply < 2 ^ 127

/-- **USDC is usable** for a payment to `r`: open to the manager and to `r`, and with a total
supply (slot 11) below `2^127` base units. -/
def UsdcUsableAt (s : State) (r : Address) : Prop :=
  usdcUsable (UsdcOpenAt s r) (storageWord usdc s 11)

/-- USDC's usability during execution. -/
def UsdcUsable (w : World) (r : Address) : Prop :=
  usdcUsable (UsdcOpen w r) (sload usdc w 11)

/-- **USDC's admin sends nothing from block `freshAt` up to the call.** Conduct, of one named
party: whoever holds the admin's key.

1. At the end of block `freshAt` the admin has no code and has sent a transaction. Read.
2. Where the call starts its nonce is what it was at the end of block `freshAt`. Read, for the
   blocks so far (an account proof at any later block's end shows the nonce); conduct, for the
   rest.

An account's nonce never falls, and it rises with each transaction the account sends and with
each delegation it signs that takes effect. So the admin has sent nothing in between and has set
no delegation; no contract can be created at an address whose nonce is not zero; and inside the
call an account without code can do nothing. Only the admin can change the implementation or the
admin, so USDC stays wired as read through the call. -/
def UsdcAdminSilent (hist : History) (freshAt : Nat) (c : CallTried) : Prop :=
  PlainAtBlockEnd hist freshAt usdcAdmin ∧
    ∃ kIn : freshAt < hist.runs.length,
      (c.made.call.start.state.get usdcAdmin).nonce
        = (hist.runs[freshAt].post.state.get usdcAdmin).nonce

/-- **What is read of USDC.** All of it by account and storage proofs at two blocks' ends.

1. Block `freshAt` is no later than block `readAt`.
2. At the end of block `freshAt` the proxy's code is `proxyCode`.
3. And the implementation's is `implCode`.
4. And the code of the `SignatureChecker` library the implementation delegate-calls is
   `checkerCode`.
5. There USDC is wired as read.
6. And initialized at version 3, so no initializer can run.
7. At the end of block `readAt` USDC is usable for a payment to `r`. -/
def UsdcRead (proxyCode implCode checkerCode : ByteArray) (hist : History) (freshAt readAt : Nat)
    (r : Address) : Prop :=
  freshAt ≤ readAt ∧ CodeAtBlockEnd hist freshAt usdc proxyCode ∧
    CodeAtBlockEnd hist freshAt usdcImpl implCode ∧
    CodeAtBlockEnd hist freshAt usdcSignatureChecker checkerCode ∧
    (∃ kIn : freshAt < hist.runs.length,
      let state := hist.runs[freshAt].post.state
      UsdcWiredAt state ∧ UsdcInitializedAt state) ∧
    ∃ mIn : readAt < hist.runs.length, UsdcUsableAt hist.runs[readAt].post.state r

/-- **What is taken of USDC from its creation**, at the end of block `freshAt`: it records no
allowance from the manager, and its balances are covered by its total supply. -/
def UsdcFromCreation (hist : History) (freshAt : Nat) : Prop :=
  noAllowanceAt usdcAllowance hist freshAt ∧
    ∀ kIn : freshAt < hist.runs.length,
      let state := hist.runs[freshAt].post.state
      balancesWithin (usdcBalance state) (storageWord usdc state 11)

/-! ### USDC's books from one reading of its whole storage (proposed, statement only) -/

/-- **USDC's whole storage is listed**: every storage word that is not zero sits at one
of USDC's plain slots or at the hash of a listed preimage (the bytes hashed for a slot; the proxy's
two named slots are listed by their names). -/
def UsdcStorageListedAt (s : State) (listed : List Bytes) : Prop :=
  ∀ slot < 2 ^ 256, storageWord usdc s slot ≠ 0 →
    slot < usdcPlainSlots ∨ ∃ pre ∈ listed, slot = keccakN pre

/-- USDC's storage listing in an execution world. -/
def UsdcStorageListed (w : World) (listed : List Bytes) : Prop :=
  UsdcStorageListedAt w.state listed

/-- **What is read of USDC's whole storage at the end of block `freshAt`.** Read, once: the words
of USDC's storage that are not zero, each with the bytes hashed for its slot, rebuilt into the
storage root that the account proof against the block's header shows. The match of the roots is
what shows that nothing is left out.

1. Every word that is not zero is at a plain slot or at the hash of a listed preimage.
2. No listed preimage is that of an allowance from the manager. Read off the list.
3. Every account whose balance preimage is listed is among `holders`. Read off the list.
4. The holders' balances sum to at most the total supply (slot 11). Computed from the words
   read. -/
def UsdcStorageReadAt (hist : History) (freshAt : Nat) (listed : List Bytes)
    (holders : Finset Address) : Prop :=
  ∃ kIn : freshAt < hist.runs.length,
    let state := hist.runs[freshAt].post.state
    UsdcStorageListedAt state listed ∧
    (∀ spender : Address, usdcAllowancePre manager spender ∉ listed) ∧
    (∀ a : Address, mapPre (addrWord a) 9 ∈ listed → a ∈ holders) ∧
    holders.sum (usdcBalance state) ≤ storageWord usdc state 11

/-- **The listed slots are kept apart from every balance word and from every allowance of the
manager** (`SlotsApart`), each account and each spender taken on its own against the list. How it
is settled: virtually certain. Among the listed preimages it is checked outright, from the list.
Against the `2^160` accounts and the `2^160` spenders, taking Keccak-256 as random, the chance
that some account's or spender's word falls within 8 slots of a listed one is below `2^-60` for a
list of up to `2^27` preimages.

The two are separate on purpose. Asking one account's balance word and one spender's allowance
word apart from each other, for every account and every spender at once, would compare `2^320`
pairs of hashes among `2^256` slots, and no hash function meets that (review of 2026-12-11). The
statement never needs it: the allowance premise is used at the manager's own spenders and the
balance premise at the holders, each against the listed words. -/
def UsdcListedApart (listed : List Bytes) : Prop :=
  (∀ a : Address, SlotsApart usdcPlainSlots (listed ++ [mapPre (addrWord a) 9])) ∧
    ∀ spender : Address, SlotsApart usdcPlainSlots (listed ++ [usdcAllowancePre manager spender])

/-- **Proposed, statement only: the route is the user's to choose (2026-12-11).** USDC's books at
the end of block `freshAt`, from one reading of its whole storage there. It concludes exactly
`UsdcFromCreation`, premise 4 of `usdc_behaves`. Nothing is asked about USDC's past: whatever ran
as USDC before is summed up by the storage it left.

1. `UsdcStorageReadAt`: the whole storage, listed with the bytes hashed for each slot, no
   allowance from the manager among them, the holders, and their balances within the supply.
   Read.
2. `UsdcListedApart`: the listed slots are apart from every balance word and every allowance of
   the manager. Virtually certain.
3. Then `UsdcFromCreation`: no allowance from the manager is recorded, and the recorded balances
   are covered by the total supply.

How it is expected to be proved: the word of the manager's allowance to a spender is at the hash
of `usdcAllowancePre manager spender`, which is not a plain slot (`SlotsApart`, second part) and
is not the hash of another listed preimage (first part, since by part 2 of the read the
allowance's preimage is not listed), so by part 1 the word is zero. The same for the balance of
an account outside `holders`, by part 3; and part 4 is the sum. -/
def usdc_books_as_read : Prop :=
  ∀ -- The chain so far, and the block at whose end USDC's whole storage is read.
    (hist : History) (freshAt : Nat)
    -- The bytes hashed for each slot of USDC that holds a word, and the accounts holding USDC.
    (listed : List Bytes) (holders : Finset Address),
    UsdcStorageReadAt hist freshAt listed holders → UsdcListedApart listed →
    UsdcFromCreation hist freshAt

/-- **Every call that runs as USDC leaves it usable**, in what code did: if USDC is usable for a
payment to `r` where the call starts, it is where the caller resumes. A call by anyone without a
role fails or changes none of this unless two of USDC's storage slots meet (`UsdcSlotsApart`), so
this asks something only of USDC's owner, pauser, blacklister and minters (by what they send:
`UsdcRolesSendNothing`).

It speaks of a call's two ends. The code that runs as USDC is fixed (`UsdcRead`,
`UsdcAdminSilent`), and in that code no call pauses the token and lifts the pause again, so
nothing is hidden between the two ends. -/
def KeepsUsdcUsable (r : Address) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    RunsAs usdc made.message.context = true → UsdcUsable made.start r → UsdcUsable after r

/-- **USDC is kept usable from the reading up to a call of the block's next transaction and
inside it**: the outcome form of USDC's roles' conduct. It is no longer a premise of `usdc_behaves`
(rule 17 asks for what each role sends, `UsdcRolesSilent`); it stays as what the sends form is to
be proved to give (`usdc_sends_keep_usable`), and as what the proof of `usdc_behaves` uses.

1. In every block after `readAt`.
2. In the block in progress, before the transaction.
3. In what the transaction did before the call, and in what the call tried (`CallMade.attempt`), so
   also in a withdrawal that would fail. -/
def UsdcKeptUsable (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (c : CallTried) (r : Address) : Prop :=
  (∀ blk ∈ hist.runs.drop (readAt + 1), KeepsUsdcUsable r (blockDid blk)) ∧
    KeepsUsdcUsable r (didSoFar landing) ∧ KeepsUsdcUsable r (c.before ++ [c.made.attempt])

/-- The selector of USDC's `pause()`. -/
def selPause : Nat := selector "pause()"

/-- The selector of USDC's `blacklist(address)`. -/
def selBlacklist : Nat := selector "blacklist(address)"

/-- The selector of USDC's `mint(address,uint256)`: the account credited, then the amount. -/
def selMint : Nat := selector "mint(address,uint256)"

#guard selPause = 0x8456cb59
#guard selBlacklist = 0xf9f92be4
#guard selMint = 0x40c10f19

/-- **USDC's roles send nothing that stops a payment to `r`**, among what code did: in each call
that enters USDC, by whoever holds each role where the call is made (the roles are read from the
world the call starts in, so a role handed on by the owner is held by its new holder from then
on). Conduct, of USDC's pauser, blacklister and minters.

1. The pauser (the low 160 bits of slot 1) sends no `pause()`.
2. The blacklister (the low 160 bits of slot 2) sends no `blacklist` of the manager or of `r`.
   USDC reads the account as the low 160 bits of the argument's word, and so does this.
3. No minter (an account whose entry in the `minters` mapping at slot 12 is set) sends a `mint`
   that would take the total supply (slot 11) to `2^127`. -/
def UsdcRolesSendNothing (r : Address) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    entersToken usdc made = true →
    (calldataSelector made.message.context.calldata = selPause →
        sentBy made ≠ wordAddr (sload usdc made.start 1)) ∧
    (calldataSelector made.message.context.calldata = selBlacklist →
        sentBy made = wordAddr (sload usdc made.start 2) →
        wordAddr (calldataWord made.message.context.calldata 0) ≠ manager ∧
          wordAddr (calldataWord made.message.context.calldata 0) ≠ r) ∧
    (calldataSelector made.message.context.calldata = selMint →
        sload usdc made.start (hashSlot (mapPre (addrWord (sentBy made)) 12) 0) % 2 ^ 8 ≠ 0 →
        sload usdc made.start 11 + calldataWord made.message.context.calldata 1 < 2 ^ 127)

/-- **USDC's roles send nothing that stops a payment to `r`, from the reading up to a call of the
block's next transaction and inside it.** Conduct, of USDC's pauser, blacklister and minters,
over the same three stretches as `UsdcKeptUsable`.

1. In every block after `readAt`.
2. In the block in progress, before the transaction.
3. In what the transaction did before the call, and in what the call tried (`CallMade.attempt`),
   so also in a withdrawal that would fail. -/
def UsdcRolesSilent (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (c : CallTried) (r : Address) : Prop :=
  (∀ blk ∈ hist.runs.drop (readAt + 1), UsdcRolesSendNothing r (blockDid blk)) ∧
    UsdcRolesSendNothing r (didSoFar landing) ∧
    UsdcRolesSendNothing r (c.before ++ [c.made.attempt])

/-- **What is asked of those who control USDC.** Conduct.

1. The proxy's admin sends nothing from block `freshAt` up to the call (`UsdcAdminSilent`), so the
   code that runs as USDC is the code read.
2. USDC's pauser, blacklister and minters send nothing that stops the payment, from block
   `readAt` up to the call and inside it (`UsdcRolesSilent`). -/
def UsdcConduct (hist : History) (freshAt readAt : Nat) (landing : BlockInProgress hist)
    (c : CallTried) (r : Address) : Prop :=
  UsdcAdminSilent hist freshAt c ∧ UsdcRolesSilent hist readAt landing c r

/-- **USDC's storage slots are kept apart**, for a payment to `r`: what the code that runs as USDC
hashed in the history and in `run`, with the words that hold the manager's balance, `r`'s balance,
the manager's allowance to any spender, and the proxy's two named slots. How it is settled:
virtually certain, as `WethSlotsApart` is. -/
def UsdcSlotsApart (hist : History) (run : List Item) (r : Address) : Prop :=
  ∀ spender : Address,
    AccountSlotsApart usdc usdcPlainSlots hist run
      [mapPre (addrWord manager) 9, mapPre (addrWord r) 9, mapPre (addrWord manager) 10,
        mapPre (addrWord spender) (hashSlot (mapPre (addrWord manager) 10) 0),
        usdcImplSlotName, usdcAdminSlotName]

/-- **Owed, statement only: what USDC's roles send keeps USDC usable.** The sends form of the
roles' conduct (`UsdcRolesSilent`, which the headline asks) gives the outcome form
(`UsdcKeptUsable`, which the proof of `usdc_behaves` uses), as rule 17 asks of a premise phrased
by outcome.

1. `UnderManagerForks`. Read.
2. `UsdcRead`: USDC's three codes, its wiring and its version at the end of block `freshAt`, and
   USDC usable at the end of block `readAt`. Read.
3. `TriedOutside`: `c` is a call tried in the block's next transaction, not made inside a use of
   USDC. It names the call.
4. `UsdcAdminSilent`: the proxy's admin sends nothing, so the code that runs as USDC is the code
   read. Conduct.
5. `UsdcSlotsApart`: USDC's hash premise. Virtually certain.
6. `UsdcRolesSilent`: the pauser, the blacklister and the minters send nothing that stops a
   payment to `r`. Conduct.
7. Then USDC is kept usable for a payment to `r` over the same stretches (`UsdcKeptUsable`).

Why it is expected to hold: in the code read, at version 3, the paused flag is set only by
`pause()` from the pauser, a blacklist flag only by `blacklist` from the blacklister, and the
supply raised only by `mint` from a minter (every initializer stops at its guard, and no other
write meets those words, by premise 5). -/
def usdc_sends_keep_usable (proxyCode implCode checkerCode : ByteArray) : Prop :=
  ∀ -- The chain so far, the block at whose end USDC's code is read, and the block at whose end
    -- USDC is read usable.
    (hist : History) (freshAt readAt : Nat)
    -- The block in progress, its next transaction, the run of that transaction's call, and a
    -- call tried in it.
    (landing : BlockInProgress hist) (tx : Jaune.Transaction) (admitted : Transaction.Admitted)
    (execution : TopLevel.Execution) (c : CallTried)
    -- The recipient of the payment.
    (r : Address),
    UnderManagerForks hist → UsdcRead proxyCode implCode checkerCode hist freshAt readAt r →
    TriedOutside usdc landing tx admitted execution c → UsdcAdminSilent hist freshAt c →
    UsdcSlotsApart hist (didSoFar landing ++ [allTried execution]) r →
    UsdcRolesSilent hist readAt landing c r →
    UsdcKeptUsable hist readAt landing c r

/-- The gas a `transfer` through USDC's proxy must be given at most, whatever the recipient holds:
every account and storage word cold, and the recipient's word set from zero. The older corpus's
walk figure (`release/usdc-20261108`, `Blanc/Lift/UsdcExact.lean`) for the same bytes; to be
re-derived by the gas walk on the landed bytes. -/
def usdcTransferGasFresh : Nat := 41604

/-- The gas a `transfer` through USDC's proxy must be given at most when the recipient's word is
not zero where the transfer starts: as `usdcTransferGasFresh`, with the last store rewriting a
word that is not zero. The older corpus's walk figure, to be re-derived as the other is. -/
def usdcTransferGasHeld : Nat := 24232

/-- **The recipient already holds USDC where each payment to it starts**: in what the call tried,
its word is not zero in the world each of the manager's `transfer`s of USDC to it starts in. -/
def RecipientHoldsAtPayment (r : Address) (run : Item) : Prop :=
  ∀ c ∈ callsAmong (ownCalls [run]), ∀ amount,
    IsManagerCall (.transfer usdc r amount) c.call → usdcWord c.call.start r ≠ 0

/-- **What is chosen for a payment in USDC**, for the payments in what the call tried (`run`).

1. The recipient is not the manager.
2. Nor the zero address: USDC refuses a transfer to it.
3. At least one call level: the proxy uses it to reach the implementation.
4. The payment is allowed the gas a `transfer` needs: `usdcTransferGasFresh` whatever the
   recipient holds, or `usdcTransferGasHeld` if the recipient already holds USDC where each
   payment starts (`RecipientHoldsAtPayment`; for a reader, its word read not zero and the
   recipient's own conduct, for a replayed transaction a check on the replay).

The uniform form, the first disjunct of part 4 alone, is the alternative put to the user
(2026-12-11): shorter, and weaker. -/
def UsdcPaymentChosen (r : Address) (payGas depth : Nat) (run : Item) : Prop :=
  r ≠ manager ∧ r ≠ 0 ∧ 1 ≤ depth ∧
    (usdcTransferGasFresh ≤ payGas ∨
      (usdcTransferGasHeld ≤ payGas ∧ RecipientHoldsAtPayment r run))

/-- **Owed, statement only: USDC behaves.** In every history under the manager's forks in which
the manager is fresh at the end of block `freshAt`: given what is read of USDC at the ends of
blocks `freshAt` and `readAt`, what is taken from its creation, that its admin sends nothing, and
that its roles send nothing that stops the payment, from block `readAt` up to a call tried in the
next transaction of a block in progress, not made inside a use of USDC, and inside that call; for
a recipient that is neither the manager nor the zero address, the gas a `transfer` needs for each
payment (`usdcTransferGasFresh`, or `usdcTransferGasHeld` where the recipient already holds USDC)
and at least one call level: USDC keeps the seven rules from block `freshAt` up to the call and
inside it, the manager holds less than `2^127` of it where the removal starts, and it pays out
within the gas each payment is allowed (`payGas`); and the proxy's account holds code and is apart
from the two contracts (`BookReadsApart`), which is expected from part 2 of `UsdcRead` alone, as
the header says.

1. `UnderManagerForks`. Read.
2. `FreshAtBlockEnd`: the manager is fresh at the end of block `freshAt`. Read. From then on the
   manager has code, which validates no signature, and USDC asks a signer that has code to
   validate its own, so from block `freshAt` on nobody can sign a permit or a transfer as the
   manager. What was signed as the manager's address before is summed up in premise 4.
3. `UsdcRead`: USDC's three codes (the proxy, the implementation and the library it
   delegate-calls), its wiring and its version at the end of block `freshAt`, and USDC usable at
   the end of block `readAt`. Read.
4. `UsdcFromCreation`. Proved, not assumed (the user, 2026-12-10); by `usdc_books_as_read` or
   from USDC's creation, the route open with the user.
5. `TriedOutside`: `c` is a call tried in the block's next transaction, not made inside a use of
   USDC. It names the call.
6. `UsdcConduct`: the proxy's admin sends nothing, and USDC's pauser, blacklister and minters
   send nothing that stops the payment. Conduct, of the admin and of those three roles.
7. `UsdcSlotsApart`: USDC's hash premise, over the history, the block so far and everything the
   transaction tried. Virtually certain.
8. `UsdcPaymentChosen`, for the payments in what the call tried. Chosen.
9. Then USDC behaves for that call (`TokenBehaves`), paying out within `payGas`. Its first part
   (`BookReadsApart`) is expected from the proxy's code read in premise 3.

`proxyCode`, `implCode` and `checkerCode` are the code of the proxy, of the implementation and of
its `SignatureChecker` library; all three hashes are in this file's header. They stay parameters
of the statement, which the walk of USDC delivers: the bytes read are in the tree as
`Blanc.Lift.Usdc.Proxy.code`, `Blanc.Lift.Usdc.Impl.code` and `Blanc.Lift.Usdc.Lib.code`, in the
`Cert.lean` of `Blanc/Lift/Usdc/Proxy`, `Impl` and `Lib`. The two gas numerals are the older
corpus's walk figures, to be re-derived by the gas walk on the landed bytes. -/
def usdc_behaves (proxyCode implCode checkerCode : ByteArray) : Prop :=
  ∀ -- The chain so far, the block at whose end USDC's code and the manager are read, and the
    -- block at whose end USDC is read in order.
    (hist : History) (freshAt readAt : Nat)
    -- The block in progress, its next transaction, the run of that transaction's call, and a
    -- call tried in it.
    (landing : BlockInProgress hist) (tx : Jaune.Transaction) (admitted : Transaction.Admitted)
    (execution : TopLevel.Execution) (c : CallTried)
    -- The recipient, the gas allowed each payment, and the call depth left to it.
    (r : Address) (payGas depth : Nat),
    UnderManagerForks hist → FreshAtBlockEnd hist freshAt →
    UsdcRead proxyCode implCode checkerCode hist freshAt readAt r → UsdcFromCreation hist freshAt →
    TriedOutside usdc landing tx admitted execution c →
    UsdcConduct hist freshAt readAt landing c r →
    UsdcSlotsApart hist (didSoFar landing ++ [allTried execution]) r →
    UsdcPaymentChosen r payGas depth c.made.attempt →
    TokenBehaves usdcBook hist freshAt landing c r payGas depth

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.weth_behaves
#assert_surface_clean Blanc.V4.Headline.usdc_behaves
#assert_surface_clean Blanc.V4.Headline.usdc_books_as_read
#assert_surface_clean Blanc.V4.Headline.usdc_sends_keep_usable

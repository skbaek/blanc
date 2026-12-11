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
the token's bytecode; the lists of premises are what I expect the proofs to need. Two things are
parameters until a walk of the token delivers them: the token's code, and the gas each `transfer`
needs.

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
* **What is still asked of USDC's other roles** (`UsdcKeptUsable`): that no call running as USDC
  pauses it, blacklists the manager or the recipient, or mints the supply up to `2^127`. The
  decision named the wiring only. Without this part the statement is false when the pauser
  pauses. It is still phrased by the two ends of a call; with the code that runs as USDC fixed,
  no call can undo its own pause. Whether it is restated by what each role sends is open.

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

* **Read**: the token's code at the end of block `freshAt`; for USDC also its library's code and
  how it is wired.
* **From the token's creation** (`NoAllowanceAt`, `BalancesWithin`): at the end of block `freshAt`
  the token records no allowance from the manager, and its recorded balances are covered (WETH: by
  the ether it holds; USDC: by its total supply). No read shows either: one ranges over every
  spender and the other over every holder. They are owed by a proof from the token's creation, the
  goal's follow-up "No approval at creation, proved" (Plans `goals/blanc-uniswap-line-v1.md`,
  section 8, follow-up 3), which is not stated here. The second fact was not in that follow-up: without it a token's
  theorem ranges over starting states in which a balance is so large that a credit wraps around or
  the manager holds more than `2^127`.
* **Conduct**, for USDC (`UsdcConduct`): the proxy's admin sends nothing (`UsdcAdminSilent`), and
  no call that runs as USDC pauses it, blacklists the manager or the recipient, or mints the
  supply up to `2^127` (`UsdcKeptUsable`).
* **Chosen**: the recipient is not the manager (for USDC, nor the zero address, which USDC
  refuses); the gas allowed the payment; for USDC, one call level for the payment, which its proxy
  uses to reach the implementation.
* **Virtually certain**: the token's storage slots are kept apart (`AccountSlotsApart`), the
  manager's hash premise for the token's own storage; for WETH, that the ether in existence fits
  (`EtherFits`), so that no credit of ether wraps around and WETH stays backed.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-! ## 0. What both statements share -/

/-- **At the end of block `freshAt` the token records no allowance from the manager** to any spender
(rule 1 of the seven). -/
def NoAllowanceAt (B : RuleBook) (hist : History) (freshAt : Nat) : Prop :=
  ∀ (kIn : freshAt < hist.runs.length) (spender : Address),
    B.allowance (stateWorld hist.runs[freshAt].post.state) manager spender = 0

/-- **The balances a token records are covered by `cap`** in a world: finitely many accounts hold
a balance, and together they hold at most `cap`. -/
def BalancesWithin (T : Token) (w : World) (cap : Nat) : Prop :=
  ∃ holders : Finset Address, (∀ a, a ∉ holders → T.balance w a = 0) ∧
    holders.sum (fun a => T.balance w a) ≤ cap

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

/-- **WETH's balances**: `balanceOf`, the mapping at slot 3 of its storage. -/
def wethToken : Token where
  addr := weth
  addr_ne_zero := by decide +kernel
  reads := [weth]
  balance w a := sload weth w (hashSlot (mapPre (addrWord a) 3) 0)
  balance_lt _ _ := U256.toNat_lt _
  balance_local w w' same := by
    funext a
    unfold sload
    rw [same weth (List.mem_singleton_self _)]

/-- **WETH with its allowances**: `allowance`, the mapping of mappings at slot 4. -/
def wethBook : RuleBook where
  token := wethToken
  allowanceReads := [weth]
  allowance w owner spender :=
    sload weth w (hashSlot (mapPre (addrWord spender) (hashSlot (mapPre (addrWord owner) 4) 0)) 0)
  allowance_local w w' same := by
    funext owner spender
    unfold sload
    rw [same weth (List.mem_singleton_self _)]

/-- The number of WETH's plain storage slots: its name, symbol and decimals, and the bases of its
two mappings (slots 0 to 4). -/
def wethPlainSlots : Nat := 5

/-- **At the end of block `freshAt` WETH's balances are covered by the ether it holds.** From WETH's
creation: it credits a balance only against ether it receives. -/
def WethBackedAt (hist : History) (freshAt : Nat) : Prop :=
  ∀ kIn : freshAt < hist.runs.length,
    BalancesWithin wethToken (stateWorld hist.runs[freshAt].post.state)
      (hist.runs[freshAt].post.state.get weth).balance.toNat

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
  CodeAtBlockEnd hist freshAt weth code ∧ NoAllowanceAt wethBook hist freshAt ∧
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
def usdcWord (w : World) (a : Address) : Nat := sload usdc w (hashSlot (mapPre (addrWord a) 9) 0)

/-- **USDC's balances**: the low 255 bits of the account's word. -/
def usdcToken : Token where
  addr := usdc
  addr_ne_zero := by decide +kernel
  reads := [usdc]
  balance w a := usdcWord w a % 2 ^ 255
  balance_lt _ _ := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 255))
    (Nat.pow_le_pow_right (by decide) (by decide))
  balance_local w w' same := by
    funext a
    unfold usdcWord sload
    rw [same usdc (List.mem_singleton_self _)]

/-- **USDC with its allowances**: the mapping of mappings at slot 10. -/
def usdcBook : RuleBook where
  token := usdcToken
  allowanceReads := [usdc]
  allowance w owner spender :=
    sload usdc w (hashSlot (mapPre (addrWord spender) (hashSlot (mapPre (addrWord owner) 10) 0)) 0)
  allowance_local w w' same := by
    funext owner spender
    unfold sload
    rw [same usdc (List.mem_singleton_self _)]

/-- **USDC is wired as read**: the proxy's implementation is the named one, and its admin the
named one. -/
def UsdcWired (w : World) : Prop :=
  sload usdc w usdcImplSlot = usdcImpl.toNat ∧ sload usdc w usdcAdminSlot = usdcAdmin.toNat

/-- **USDC is open to the manager and to `r`**: it is not paused (the flag beside the pauser in
slot 1), and neither account is blacklisted. -/
def UsdcOpen (w : World) (r : Address) : Prop :=
  sload usdc w 1 / 2 ^ 160 % 2 ^ 8 = 0 ∧ usdcWord w manager < 2 ^ 255 ∧ usdcWord w r < 2 ^ 255

/-- **USDC is usable** for a payment to `r`: open to the manager and to `r`, and with a total
supply (slot 11) below `2^127` base units. -/
def UsdcUsable (w : World) (r : Address) : Prop :=
  UsdcOpen w r ∧ sload usdc w 11 < 2 ^ 127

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
6. At the end of block `readAt` USDC is usable for a payment to `r`. -/
def UsdcRead (proxyCode implCode checkerCode : ByteArray) (hist : History) (freshAt readAt : Nat)
    (r : Address) : Prop :=
  freshAt ≤ readAt ∧ CodeAtBlockEnd hist freshAt usdc proxyCode ∧
    CodeAtBlockEnd hist freshAt usdcImpl implCode ∧
    CodeAtBlockEnd hist freshAt usdcSignatureChecker checkerCode ∧
    (∃ kIn : freshAt < hist.runs.length, UsdcWired (stateWorld hist.runs[freshAt].post.state)) ∧
    ∃ mIn : readAt < hist.runs.length, UsdcUsable (stateWorld hist.runs[readAt].post.state) r

/-- **What is taken of USDC from its creation**, at the end of block `freshAt`: it records no
allowance from the manager, and its balances are covered by its total supply. -/
def UsdcFromCreation (hist : History) (freshAt : Nat) : Prop :=
  NoAllowanceAt usdcBook hist freshAt ∧
    ∀ kIn : freshAt < hist.runs.length,
      BalancesWithin usdcToken (stateWorld hist.runs[freshAt].post.state)
        (sload usdc (stateWorld hist.runs[freshAt].post.state) 11)

/-- **Every call that runs as USDC leaves it usable**, in what code did: if USDC is usable for a
payment to `r` where the call starts, it is where the caller resumes. A call by anyone without a
role fails or changes none of this unless two of USDC's storage slots meet (`UsdcSlotsApart`), so
this asks something only of USDC's owner, pauser, blacklister and minters.

It speaks of a call's two ends. The code that runs as USDC is fixed (`UsdcRead`,
`UsdcAdminSilent`), and in that code no call pauses the token and lifts the pause again, so
nothing is hidden between the two ends. -/
def KeepsUsdcUsable (r : Address) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    RunsAs usdc made.message.context = true → UsdcUsable made.start r → UsdcUsable after r

/-- **USDC is kept usable from the reading up to a call of the block's next transaction and
inside it.** Conduct, of USDC's pauser, blacklister, minters and owner: none pauses the token,
blacklists the manager or the recipient, or mints the supply up to `2^127`.

1. In every block after `readAt`.
2. In the block in progress, before the transaction.
3. In what the transaction did before the call, and in what the call tried (`CallMade.attempt`), so
   also in a withdrawal that would fail. -/
def UsdcKeptUsable (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (c : CallTried) (r : Address) : Prop :=
  (∀ blk ∈ hist.runs.drop (readAt + 1), KeepsUsdcUsable r (blockDid blk)) ∧
    KeepsUsdcUsable r (didSoFar landing) ∧ KeepsUsdcUsable r (c.before ++ [c.made.attempt])

/-- **What is asked of those who control USDC.** Conduct.

1. The proxy's admin sends nothing from block `freshAt` up to the call (`UsdcAdminSilent`), so the
   code that runs as USDC is the code read.
2. USDC is kept usable from block `readAt` up to the call and inside it (`UsdcKeptUsable`). -/
def UsdcConduct (hist : History) (freshAt readAt : Nat) (landing : BlockInProgress hist)
    (c : CallTried) (r : Address) : Prop :=
  UsdcAdminSilent hist freshAt c ∧ UsdcKeptUsable hist readAt landing c r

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

/-- **What is chosen for a payment in USDC.**

1. The recipient is not the manager.
2. Nor the zero address: USDC refuses a transfer to it.
3. The payment is allowed at least `gas` gas.
4. And at least one call level: the proxy uses it to reach the implementation. -/
def UsdcPaymentChosen (gas : Nat) (r : Address) (payGas depth : Nat) : Prop :=
  r ≠ manager ∧ r ≠ 0 ∧ gas ≤ payGas ∧ 1 ≤ depth

/-- **Owed, statement only: USDC behaves.** In every history under the manager's forks in which
the manager is fresh at the end of block `freshAt`: given what is read of USDC at the ends of
blocks `freshAt` and `readAt`, what is taken from its creation, that its admin sends nothing, and
that it is kept usable from block `readAt` up to a call tried in the next transaction of a block
in progress, not made inside a use of USDC, and inside that call; for a recipient that is neither the manager nor the zero address, at least `gas` gas for
each payment and at least one call level: USDC keeps the seven rules from block `freshAt` up to the
call and inside it, the manager holds less than `2^127` of it where the removal starts, and it
pays out; and the proxy's account holds code and is apart from the two contracts
(`BookReadsApart`), which is expected from part 2 of `UsdcRead` alone, as the header says.

1. `UnderManagerForks`. Read.
2. `FreshAtBlockEnd`: the manager is fresh at the end of block `freshAt`. Read. The manager's code
   validates no signature, and USDC asks a signer that has code to validate its own, so nobody can
   sign a permit or a transfer as the manager.
3. `UsdcRead`: USDC's three codes (the proxy, the implementation and the library it
   delegate-calls), its wiring, and USDC usable at the end of block `readAt`. Read.
4. `UsdcFromCreation`. From its creation.
5. `TriedOutside`: `c` is a call tried in the block's next transaction, not made inside a use of
   USDC. It names the call.
6. `UsdcConduct`: the proxy's admin sends nothing, and USDC is kept usable. Conduct, of the admin
   and of USDC's pauser, blacklister, minters and owner.
7. `UsdcSlotsApart`: USDC's hash premise, over the history, the block so far and everything the
   transaction tried. Virtually certain.
8. `UsdcPaymentChosen`. Chosen.
9. Then USDC behaves for that call (`TokenBehaves`). Its first part (`BookReadsApart`) is
   expected from the proxy's code read in premise 3.

`proxyCode`, `implCode` and `checkerCode` are the code of the proxy, of the implementation and of
its `SignatureChecker` library (the first two hashes are in this file's header; the library's was
not read), and `gas` what a `transfer` needs; all four are parameters until a walk of USDC
delivers them. -/
def usdc_behaves (proxyCode implCode checkerCode : ByteArray) (gas : Nat) : Prop :=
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
    UsdcPaymentChosen gas r payGas depth →
    TokenBehaves usdcBook hist freshAt landing c r payGas depth

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.weth_behaves
#assert_surface_clean Blanc.V4.Headline.usdc_behaves

import Blanc.Uniswap.V4.Headline.WithdrawalCall

/-!
# What is owed for WETH and USDC: two statements (a first draft for the user's review)

The withdrawal statements ask of each token of the pool that it behaves (`TokenBehaves`): it
keeps the seven rules, the manager holds less than `2^127` of it where the removal starts, and it
pays out. A reader settles that by a theorem about the token. This file states that theorem for
WETH and for USDC, so that the reader's derivation (Plans
`reports/v4-withdrawal-situated-test-20261207.md`) rests on fixed text.

**Statements only, and a first draft.** Neither is proved, and neither has been checked against
the token's bytecode; the lists of premises are what I expect the proofs to need. Two things are
parameters until a walk of the token delivers them: the token's code, and the gas each `transfer`
needs.

## Which call they are about

Each concludes `TokenBehaves` for **any call tried in the next transaction of a block in
progress** (`TriedInNext`), at any call depth the token's `transfer` can run at. So one theorem
serves a withdrawal sent as a transaction (the transaction's own call is one of the calls tried,
`ownCall_tried`), a withdrawal made by a call, and one made through `ALMProxy` or a Safe (the
position manager's call there is found among the calls tried, by the definition of `callsTried`).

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

## What each theorem takes

* **Read**: the token's code at the end of block `freshAt`; for USDC also how it is wired and that
  its admin has been quiet since.
* **From the token's creation** (`NoAllowanceAt`, `BalancesWithin`): at the end of block `freshAt`
  the token records no allowance from the manager, and its recorded balances are covered (WETH: by
  the ether it holds; USDC: by its total supply). No read shows either: one ranges over every
  spender and the other over every holder. They are owed by a proof from the token's creation, the
  goal's follow-up "No approval at creation, proved" (`blanc-uniswap-line-v6.md`, section 12, item
  3), which is not stated here. The second fact was not in that follow-up: without it a token's
  theorem ranges over starting states in which a balance is so large that a credit wraps around or
  the manager holds more than `2^127`.
* **Conduct**, for USDC: every call that runs as USDC leaves it in order (`UsdcKeptInOrder`).
* **Chosen**: the recipient is not the manager (for USDC, nor the zero address, which USDC
  refuses); the gas allowed the payment; for USDC, one call level for the payment, which its proxy
  uses to reach the implementation.
* **Virtually certain**: the token's storage slots are kept apart (`TokenSlotsApart`), the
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

/-- **A token's storage slots are kept apart**: what the code that runs as the token hashed in the
history and in `run`, with the storage words the theorem watches (`watched`), are more than 8
slots apart, clear of the token's `plain` first slots, and clear of the top of the slot space
(`SlotsApart`, the manager's hash premise, in `Headline/Solvency.lean`). A token keeps each
balance and each allowance at a slot it computes by hashing; if two of those slots met, a change
to one account's word would change another's. -/
def TokenSlotsApart (tok : Address) (plain : Nat) (hist : History) (run : List Item)
    (watched : List Bytes) : Prop :=
  SlotsApart plain
    ((hist.runs.flatMap fun r => hashedBy tok (blockDid r)) ++ hashedBy tok run ++ watched)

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
and the manager's allowance to any spender. How it is settled: virtually certain, as the manager's
own hash premise is.

It is asked for every spender, because rule 3 speaks of every allowance from the manager. Taking
Keccak-256 as random, the chance that some spender's word is met by accident is about `2^-92` for
each hash WETH's code has computed (there are `2^160` spenders), so below `2^-50` even after
`2^40` hashes; making it happen on purpose is a near-collision, about `2^126` hash computations. -/
def WethSlotsApart (hist : History) (run : List Item) (r : Address) : Prop :=
  ∀ spender : Address,
    TokenSlotsApart weth wethPlainSlots hist run
      [mapPre (addrWord manager) 3, mapPre (addrWord r) 3, mapPre (addrWord manager) 4,
        mapPre (addrWord spender) (hashSlot (mapPre (addrWord manager) 4) 0)]

/-- **Owed, statement only: WETH behaves.** In every history under the manager's forks, given
what is taken about WETH at the end of block `freshAt`: for any call tried in the next transaction
of a block in progress, a recipient other than the manager, at least `gas` gas for each payment
and any call depth, WETH keeps the seven rules from block `freshAt` up to the call and inside it,
the manager holds less than `2^127` of it where the removal starts, and it pays out. Nothing is
asked of anyone's conduct: WETH's code cannot be changed or stopped.

1. `UnderManagerForks`. Read.
2. `WethGiven`: WETH's code as read, what is taken from its creation, and that the ether in
   existence fits.
3. `TriedInNext`: `c` is a call tried in the block's next transaction. It names the call.
4. `WethSlotsApart`: WETH's hash premise, over the history, the block so far and everything the
   transaction tried. Virtually certain.
5. The recipient is not the manager. Chosen.
6. Each payment is allowed at least `gas` gas. Chosen.
7. Then WETH behaves for that call (`TokenBehaves`), at any call depth: its `transfer` calls
   nothing.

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
    TriedInNext landing tx admitted execution c →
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
  balance_lt _ _ := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)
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

/-- **USDC is in order** for a payment to `r`: wired as read, open to the manager and to `r`, and
with a total supply (slot 11) below `2^127` base units. -/
def UsdcInOrder (w : World) (r : Address) : Prop :=
  UsdcWired w ∧ UsdcOpen w r ∧ sload usdc w 11 < 2 ^ 127

/-- **USDC's admin has been quiet from block `freshAt` to block `readAt`**: at the end of block
`freshAt` it has no code and has sent a transaction, and at the end of block `readAt` its nonce is
what it was. So it has sent nothing in between, and only the admin can change the implementation.
Two account proofs show it. -/
def UsdcAdminQuiet (hist : History) (freshAt readAt : Nat) : Prop :=
  PlainAtBlockEnd hist freshAt usdcAdmin ∧
    ∃ (kIn : freshAt < hist.runs.length) (mIn : readAt < hist.runs.length),
      (hist.runs[readAt].post.state.get usdcAdmin).nonce
        = (hist.runs[freshAt].post.state.get usdcAdmin).nonce

/-- **What is read of USDC.** All of it by account and storage proofs at two blocks' ends.

1. Block `freshAt` is no later than block `readAt`.
2. At the end of block `freshAt` the proxy's code is `proxyCode`.
3. And the implementation's is `implCode`.
4. There USDC is wired as read.
5. The admin has been quiet from block `freshAt` to block `readAt`.
6. At the end of block `readAt` USDC is in order for a payment to `r`. -/
def UsdcRead (proxyCode implCode : ByteArray) (hist : History) (freshAt readAt : Nat)
    (r : Address) : Prop :=
  freshAt ≤ readAt ∧ CodeAtBlockEnd hist freshAt usdc proxyCode ∧
    CodeAtBlockEnd hist freshAt usdcImpl implCode ∧
    (∃ kIn : freshAt < hist.runs.length, UsdcWired (stateWorld hist.runs[freshAt].post.state)) ∧
    UsdcAdminQuiet hist freshAt readAt ∧
    ∃ mIn : readAt < hist.runs.length, UsdcInOrder (stateWorld hist.runs[readAt].post.state) r

/-- **What is taken of USDC from its creation**, at the end of block `freshAt`: it records no
allowance from the manager, and its balances are covered by its total supply. -/
def UsdcFromCreation (hist : History) (freshAt : Nat) : Prop :=
  NoAllowanceAt usdcBook hist freshAt ∧
    ∀ kIn : freshAt < hist.runs.length,
      BalancesWithin usdcToken (stateWorld hist.runs[freshAt].post.state)
        (sload usdc (stateWorld hist.runs[freshAt].post.state) 11)

/-- **Every call that runs as USDC leaves it in order**, in what code did: if USDC is in order
for a payment to `r` where the call starts, it is where the caller resumes. A call by anyone
without a role fails or changes none of this unless two of USDC's storage slots meet
(`UsdcSlotsApart`), so this asks something only of USDC's owner, admin, pauser, blacklister and
minters. -/
def KeepsUsdcInOrder (r : Address) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    RunsAs usdc made.message.context = true → UsdcInOrder made.start r → UsdcInOrder after r

/-- **USDC is kept in order from the reading up to a call of the block's next transaction and
inside it.** Conduct, of USDC's controller: it installs no other code, does not pause the token,
does not blacklist the manager or the recipient, and does not mint the supply up to `2^127`.

1. In every block after `readAt`.
2. In the block in progress, before the transaction.
3. In what the transaction did before the call, and in what the call tried (`CallMade.attempt`), so
   also in a withdrawal that would fail. -/
def UsdcKeptInOrder (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (c : CallTried) (r : Address) : Prop :=
  (∀ blk ∈ hist.runs.drop (readAt + 1), KeepsUsdcInOrder r (blockDid blk)) ∧
    KeepsUsdcInOrder r (didSoFar landing) ∧ KeepsUsdcInOrder r (c.before ++ [c.made.attempt])

/-- **USDC's storage slots are kept apart**, for a payment to `r`: what the code that runs as USDC
hashed in the history and in `run`, with the words that hold the manager's balance, `r`'s balance,
the manager's allowance to any spender, and the proxy's two named slots. How it is settled:
virtually certain, as `WethSlotsApart` is. -/
def UsdcSlotsApart (hist : History) (run : List Item) (r : Address) : Prop :=
  ∀ spender : Address,
    TokenSlotsApart usdc usdcPlainSlots hist run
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
blocks `freshAt` and `readAt`, what is taken from its creation, and that it is kept in order from
block `readAt` up to a call tried in the next transaction of a block in progress and inside that
call; for a recipient that is neither the manager nor the zero address, at least `gas` gas for
each payment and at least one call level: USDC keeps the seven rules from block `freshAt` up to the
call and inside it, the manager holds less than `2^127` of it where the removal starts, and it
pays out.

1. `UnderManagerForks`. Read.
2. `FreshAtBlockEnd`: the manager is fresh at the end of block `freshAt`. Read. The manager's code
   validates no signature, and USDC asks a signer that has code to validate its own, so nobody can
   sign a permit or a transfer as the manager.
3. `UsdcRead`: USDC's two codes, its wiring, its admin quiet, and USDC in order at the end of
   block `readAt`. Read.
4. `UsdcFromCreation`. From its creation.
5. `TriedInNext`: `c` is a call tried in the block's next transaction. It names the call.
6. `UsdcKeptInOrder`. Conduct, of USDC's controller.
7. `UsdcSlotsApart`: USDC's hash premise, over the history, the block so far and everything the
   transaction tried. Virtually certain.
8. `UsdcPaymentChosen`. Chosen.
9. Then USDC behaves for that call (`TokenBehaves`).

`proxyCode` and `implCode` are the proxy's and the implementation's code (their hashes are in this
file's header), and `gas` what a `transfer` needs; all three are parameters until a walk of USDC
delivers them. -/
def usdc_behaves (proxyCode implCode : ByteArray) (gas : Nat) : Prop :=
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
    UsdcRead proxyCode implCode hist freshAt readAt r → UsdcFromCreation hist freshAt →
    TriedInNext landing tx admitted execution c →
    UsdcKeptInOrder hist readAt landing c r →
    UsdcSlotsApart hist (didSoFar landing ++ [allTried execution]) r →
    UsdcPaymentChosen gas r payGas depth →
    TokenBehaves usdcBook hist freshAt landing c r payGas depth

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.weth_behaves
#assert_surface_clean Blanc.V4.Headline.usdc_behaves

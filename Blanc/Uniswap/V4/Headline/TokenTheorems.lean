import Blanc.Uniswap.V4.Headline.Withdrawal

/-!
# What is owed for WETH and USDC: two statements (a first draft for the user's review)

The withdrawal headline (`v4_withdraws_headline`) asks of each token of the pool that it behaves
(`TokenBehaves`): it keeps the seven rules, the manager holds less than `2^127` of it where the
removal starts, and it pays out. A reader settles that by a theorem about the token. This file
states that theorem for WETH and for USDC, so that the reader's derivation (Plans
`reports/v4-withdrawal-situated-test-20261207.md`) rests on fixed text.

**Statements only, and a first draft.** Neither is proved, and neither has been checked against
the token's bytecode; the lists of premises are what I expect the proofs to need. The gas each
`transfer` needs is a parameter until a walk of the token delivers it.

## What was read from the chain (2026-12-07, block 26,577,483, public endpoints)

* WETH (`0xC02a…6Cc2`): code hash; `balanceOf` of one holder equals the storage word at the
  mapping slot with base 3. The allowance base 4 follows from the source's layout and was not
  checked against a live allowance.
* USDC (`0xA0b8…eB48`): the proxy's code hash; its implementation slot holds `0x4350…02dd` and
  its admin slot `0x807a…95d2`; the implementation's code hash; `balanceOf` of one holder equals
  the word at the mapping slot with base 9; `totalSupply` equals slot 11, so the allowances are at
  base 10; slot 1 holds the pauser, with the paused flag clear.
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
* **Chosen**: the recipient is not the manager; the gas allowed the payment.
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

/-- **At the end of block `j` the code at `a` hashes to `hash`.** An account proof against the
block's state root shows it. -/
def CodeHashAtBlockEnd (hist : History) (j : Nat) (a : Address) (hash : Nat) : Prop :=
  ∃ inHist : j < hist.runs.length, keccakN (hist.runs[j].post.state.getCode a).toList = hash

/-! ## 1. WETH -/

/-- WETH's address on mainnet. -/
def weth : Address := 0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2

/-- The Keccak-256 hash of WETH's code (the WETH9 runtime). -/
def wethCodeHash : Nat := 0xd0a06b12ac47863b5c7be4185c2deaad1c61557033f56c7d4ea74429cbb25e23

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

/-- **At the end of block `freshAt` WETH's balances are covered by the ether it holds.** From WETH's
creation: it credits a balance only against ether it receives. -/
def WethBackedAt (hist : History) (freshAt : Nat) : Prop :=
  ∀ kIn : freshAt < hist.runs.length,
    BalancesWithin wethToken (stateWorld hist.runs[freshAt].post.state)
      (hist.runs[freshAt].post.state.get weth).balance.toNat

/-- **What the WETH statement takes about WETH and the chain.**

1. At the end of block `freshAt` WETH's code is the WETH9 runtime. Read.
2. There it records no allowance from the manager. From its creation.
3. There its balances are covered by the ether it holds. From its creation.
4. Where the transaction starts, less than `2^127` wei exist. Virtually certain. -/
def WethGiven (hist : History) (freshAt : Nat) (landing : BlockInProgress hist) : Prop :=
  CodeHashAtBlockEnd hist freshAt weth wethCodeHash ∧ NoAllowanceAt wethBook hist freshAt ∧
    WethBackedAt hist freshAt ∧ totalEther landing.state < 2 ^ 127

/-- **Owed, statement only: WETH behaves.** In every history under the manager's forks, given
what is taken about WETH at the end of block `freshAt`: for a recipient other than the manager and
at least `gas` gas for each payment, WETH keeps the seven rules from block `freshAt` through the
transaction, the manager holds less than `2^127` of it where the removal starts, and it pays out.
Nothing is asked of anyone's conduct: WETH's code cannot be changed or stopped. -/
def weth_behaves (gas : Nat) : Prop :=
  ∀ (hist : History) (freshAt : Nat) (landing : BlockInProgress hist) (execution : TopLevel.Execution)
    (r : Address) (g : Nat),
    UnderManagerForks hist → WethGiven hist freshAt landing → r ≠ manager → gas ≤ g →
    TokenBehaves wethBook hist freshAt landing execution r g

/-! ## 2. USDC -/

/-- USDC's address on mainnet: the proxy that holds its storage. -/
def usdc : Address := 0xA0b86991c6218b36c1d19D4a2e9Eb0cE3606eB48

/-- The implementation the proxy runs (FiatToken v2.2). -/
def usdcImpl : Address := 0x43506849D7C04F9138D1A2050bbF3A0c054402dd

/-- The proxy's admin: the one account that can change the implementation. -/
def usdcAdmin : Address := 0x807a96288A1A408dBC13DE2b1d087d10356395d2

/-- The Keccak-256 hash of the proxy's code. -/
def usdcProxyCodeHash : Nat := 0xd80d4b7c890cb9d6a4893e6b52bc34b56b25335cb13716e0d1d31383e6b41505

/-- The Keccak-256 hash of the implementation's code. -/
def usdcImplCodeHash : Nat := 0xcdfb7d322961af3acae7a8f7ee8b69c205b36f576cc5b077f170c7eb8ecbe3ea

/-- The proxy's storage slot for its implementation (`keccak256("org.zeppelinos.proxy.implementation")`). -/
def usdcImplSlot : Nat := 0x7050c9e0f4ca769c69bd3a8ef740bc37934f8e2c036e5a723fd8ee048ed3f8c3

/-- The proxy's storage slot for its admin (`keccak256("org.zeppelinos.proxy.admin")`). -/
def usdcAdminSlot : Nat := 0x10d6a54a4754c8869d6886b5f5d7fbfa5b4522237ea5c60d11bc4e7a1ff9390b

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
2. At the end of block `freshAt` the proxy's code is as named.
3. So is the implementation's.
4. There USDC is wired as read.
5. The admin has been quiet from block `freshAt` to block `readAt`.
6. At the end of block `readAt` USDC is in order for a payment to `r`. -/
def UsdcRead (hist : History) (freshAt readAt : Nat) (r : Address) : Prop :=
  freshAt ≤ readAt ∧ CodeHashAtBlockEnd hist freshAt usdc usdcProxyCodeHash ∧
    CodeHashAtBlockEnd hist freshAt usdcImpl usdcImplCodeHash ∧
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
without a role fails or changes none of this, so this asks something only of USDC's owner, admin,
pauser, blacklister and minters. -/
def KeepsUsdcInOrder (r : Address) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    RunsAs usdc made.message.context = true → UsdcInOrder made.start r → UsdcInOrder after r

/-- **USDC is kept in order from the reading to the withdrawal and through it.** Conduct, of
USDC's controller: it installs no other code, does not pause the token, does not blacklist the
manager or the recipient, and does not mint the supply up to `2^127`.

1. In every block after `readAt`.
2. In the withdrawal's own block, before it.
3. In what the withdrawal tried (`attempt`), so also in one that would fail. -/
def UsdcKeptInOrder (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (r : Address) : Prop :=
  (∀ blk ∈ hist.runs.drop (readAt + 1), KeepsUsdcInOrder r (blockDid blk)) ∧
    KeepsUsdcInOrder r (didSoFar landing) ∧ KeepsUsdcInOrder r [attempt execution]

/-- **Owed, statement only: USDC behaves.** In every history under the manager's forks in which
the manager is fresh at the end of block `freshAt` (its code validates no signature, so nobody can
sign as the manager): given what is read of USDC at the ends of blocks `freshAt` and `readAt`, what
is taken from its creation, and that it is kept in order from block `readAt` through the withdrawal;
for a recipient other than the manager and at least `gas` gas for each payment: USDC keeps the seven
rules from block `freshAt` through the transaction, the manager holds less than `2^127` of it where
the removal starts, and it pays out. (Its `transfer` needs one call level, to reach the
implementation; a payment is given 1019.) -/
def usdc_behaves (gas : Nat) : Prop :=
  ∀ (hist : History) (freshAt readAt : Nat) (landing : BlockInProgress hist) (execution : TopLevel.Execution)
    (r : Address) (g : Nat),
    UnderManagerForks hist → FreshAtBlockEnd hist freshAt → UsdcRead hist freshAt readAt r →
    UsdcFromCreation hist freshAt → UsdcKeptInOrder hist readAt landing execution r →
    r ≠ manager → gas ≤ g →
    TokenBehaves usdcBook hist freshAt landing execution r g

end Blanc.V4.Headline

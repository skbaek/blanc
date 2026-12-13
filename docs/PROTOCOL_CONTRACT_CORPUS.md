# Protocol-contract corpus

Does PoolManager hold enough to cover a Uniswap v4 position? Did
PositionManager change the right position? Will the recipient get paid?
Each link gives the assumptions and Lean evidence behind one answer.

## Matrix

| Row | PoolManager | PositionManager | USDC | ALMProxy |
|---|---|---|---|---|
| Backing | [At locked observations, balances cover claims, protocol fees and position obligations.](#poolmanager-backing) | N/A (pool balances sit in PoolManager) | [The specified USDC code meets the token rules and answers qualifying payment attempts.](#usdc-backing) | N/A (holder, no reserve claim) |
| Fees | [Liquidity calls report gross fees, and undisturbed positions accumulate in-range credits.](#poolmanager-fees) | N/A (growth tracked in PoolManager) | N/A (token, no fee calculation) | N/A (forwards requests only here) |
| Actions | N/A (requests enter PositionManager) | [Successful mint, increase and decrease requests change liquidity by the specified amount.](#positionmanager-actions) | N/A (no position instructions) | N/A (withdrawal path only) |
| Conduct | N/A (owner permissions checked in PositionManager) | [Owner-side restrictions preserve the position and prevent new authority over it.](#positionmanager-conduct) | [Restrictions on USDC roles preserve payment usability for the chosen recipient.](#usdc-conduct) | N/A (controller role assumed at entry) |
| Withdrawal | N/A (payout proved via PositionManager) | [An eligible owner request pays the principal at removal and fees on the whole position.](#positionmanager-withdrawal) | N/A (token payment covered under Backing) | [A controller can forward the withdrawal for a position owned by ALMProxy.](#almproxy-withdrawal) |

Each result is conditional on a history in Jaune's EVM semantics. The
manager histories cover Cancun, Prague, Osaka, BPO1 and BPO2. A fresh
reading at a block end fixes the runtime and requires storage to be zero
outside the owner slot for PoolManager, or outside the name, symbol and
next token ID slots for PositionManager. The individual statements specify
the exact hash and storage separation conditions. Applying a theorem to
an actual withdrawal requires evidence for its history and premises.

An N/A cell assigns no separate result to that contract in this row.
The [deployed bytecode claim map](DEPLOYED_BYTECODE_CLAIM_MAP.md) identifies
the code used by the four families.

## PoolManager-Backing

At locked observations, balances cover claims, protocol fees and position obligations.

### Premises

Take any finite sets of claim holders and positions, and one currency at a time.
Start with a fresh PoolManager. Observe a later block end or the start of a
successful call that ran code and whose effects the block kept. PoolManager must
be locked at that observation. The storage slots used for the calculation must
satisfy the separation conditions.

For ether, the supply at the start of each subsequent block plus its validator
withdrawals must fit in 256 bits. For a token, the seven account rules require
zero allowance from PoolManager to every spender at the fresh reading and
constrain later balances, allowances and transfer replies through the observed
block. For tokens supporting signatures, those rules also constrain what a
signature can authorize against PoolManager. The honesty step below is an
intermediate theorem with an explicit assumption on token behaviour.

### Non-claims

The coverage inequality makes no promise during an unlocked operation. It
requires no cooperation from a hook, but gives no guarantee that a hook will
allow a withdrawal. It establishes neither token compliance nor market value.

### Evidence

| Components | Theorem | Pin |
|---|---|---|
| ether | `Blanc.V4.Headline.v4_solvent_ether_headline_native` (`Blanc/Uniswap/V4/Proof/SolvencyEtherProof.lean:1287`) | `thm:Blanc.V4.Headline.v4_solvent_ether_headline_native` |
| token-rules | `Blanc.V4.Headline.v4_solvent_by_rules_headline_native` (`Blanc/Uniswap/V4/Proof/SolvencyByRulesCallProof.lean:1265`) | `thm:Blanc.V4.Headline.v4_solvent_by_rules_headline_native` |
| honesty-step | `Blanc.V4.Headline.v4_solvent_given_honesty_native` (`Blanc/Uniswap/V4/Proof/SolvencyTokenProof.lean:1535`) | `thm:Blanc.V4.Headline.v4_solvent_given_honesty_native` |

## USDC-Backing

The specified USDC code meets the token rules and answers qualifying payment attempts.

### Premises

Read the deployed proxy, implementation and SignatureChecker library, the
implementation and admin slots, and initialized version 3 at the fresh
PoolManager reading. At that point PoolManager has granted no allowance, and
balances are covered by the recorded supply. These two facts are inputs to
this theorem. Establishing them from [USDC history](../Blanc/Composition/Uniswap/V4/Usdc/CreationReadings.lean)
requires deployment, upgrade and traffic observations and excludes signature
recovery to PoolManager over the specified interval through its deployment
block. The token theorem also needs the readings and restrictions in
[USDC conduct](#usdc-conduct), including entry outside an active USDC frame.

The recipient differs from zero and PoolManager. Leave at least one level of
call depth and provide 41,604 gas for a transfer, or 24,232 if the recipient
already holds USDC at each payment. The result covers the rules up to and
inside the selected call, the balance limit at removal and the response to
each qualifying transfer.

### Non-claims

For an outside call, accounting compares entry with return. A reverted credit
does not survive. A successful transfer attempt does not guarantee that a
surrounding transaction keeps it. No claim here extends to arbitrary proxy
upgrades, proves the alternative whole-storage argument, or establishes the
issuer's off-chain reserves.

### Evidence

| Components | Theorem | Pin |
|---|---|---|
| token-behaviour | `Blanc.V4.Headline.usdc_behaves_proved` (`Blanc/Composition/Uniswap/V4/Usdc/Behaves.lean:27`) | `thm:Blanc.V4.Headline.usdc_behaves_proved` |

## PoolManager-Fees

Liquidity calls report gross fees, and undisturbed positions accumulate in-range credits.

### Premises

Start with a fresh PoolManager and separate the storage hashes for the
position. For each pool operation that took effect and each block end, track
liquidity from the position's own changes. On either side, the gross fee at a
liquidity call is the accrued growth times the liquidity before the call,
divided by 2^128 and rounded down. The call resets that growth.

For the interval result, read positive liquidity at a block end. If no
liquidity call on this position takes effect before the selected later
moment, liquidity stays fixed and the intervening in-range swap and donation
credits add to the reading, with 256-bit wraparound.

### Non-claims

The reported gross fee does not determine the net amount a hook leaves to the
holder. This accounting result promises neither a future return nor delivery
to a recipient.

### Evidence

| Components | Theorem | Pin |
|---|---|---|
| per-operation | `Blanc.V4.Headline.v4_fees_owed_headline_native` (`Blanc/Uniswap/V4/Proof/FeesOwedProof.lean:865`) | `thm:Blanc.V4.Headline.v4_fees_owed_headline_native` |
| interval | `Blanc.V4.Headline.v4_fees_accrue_undisturbed_native` (`Blanc/Uniswap/V4/Proof/FeesAccrueUndisturbedClosed.lean:10`) | `thm:Blanc.V4.Headline.v4_fees_accrue_undisturbed_native` |

## PositionManager-Actions

Successful mint, increase and decrease requests change liquidity by the specified amount.

### Premises

Read both managers fresh by the reference block. A later block keeps the
successful call carrying the specified request. Its encoded length is below
2^32 bytes, its companion actions meet the settlement restrictions and the
relevant storage slots are separate. Additions also require zero liquidity
for every PositionManager position at its fresh reading, correct pool-key
filing and no calls from address zero to PositionManager since then.
A decrease requires a nonzero sender.

The manager receives one matching liquidity instruction. The resulting
position, owner, liquidity and fee accounting match the request. On each side,
the charge excluding fees respects the maximum for additions and the credit
excluding fees meets the minimum for decreases. The more specific principal
equalities depend on the hook flags.

### Non-claims

The result is conditional on success. It does not prove that a request will
succeed, that Permit2 debits a wallet for a specified sum, or that a credit
has reached the recipient. See [withdrawal](#positionmanager-withdrawal) for
the path that also pays out.

### Evidence

| Components | Theorem | Pin |
|---|---|---|
| addition | `Blanc.V4.Proof.v4_adds_as_asked_owners_closed` (`Blanc/Composition/Uniswap/V4/Proof/AsAskedOwnersClosed.lean:68`) | `thm:Blanc.V4.Proof.v4_adds_as_asked_owners_closed` |
| removal | `Blanc.V4.Proof.v4_removes_as_asked_closed` (`Blanc/Composition/Uniswap/V4/Proof/AsAskedOwnersClosed.lean:63`) | `thm:Blanc.V4.Proof.v4_removes_as_asked_closed` |

## PositionManager-Conduct

Owner-side restrictions preserve the position and prevent new authority over it.

### Premises

Read the position after both fresh readings, with a nonzero owner and nonzero
tick spacing. The owner and accounts already authorized at the reading make
no successful request naming the position, the owner makes no successful
operator-setting request, and PositionManager accepts no relevant permit.
The statements specify which calls count over completed blocks, the block
prefix and calls out during a withdrawal. They require the relevant storage
and caller slots to be separate and exclude calls from zero over the stated
span. The withdrawal and call forms also require the matching request, entry
or execution facts.

At later block ends the owner, position, liquidity, fee checkpoints,
subscriber data and position information above its low byte agree with
the reading. With the account-specific separation premise, later authority
implies authority at the reading. The companion results connect the conduct
conditions to an undisturbed fee interval and to the preservation needed
before and inside a withdrawal.

### Non-claims

An already authorized operator is part of the owner's side. Silence by the
owner alone does not suffice. The result does not freeze the pool price,
accrued fees or every byte of contract storage.

### Evidence

| Components | Theorem | Pin |
|---|---|---|
| block-ends | `Blanc.V4.Headline.v4_position_kept` (`Blanc/Composition/Uniswap/V4/Proof/IntegrityHeadline.lean:148`) | `thm:Blanc.V4.Headline.v4_position_kept` |
| withdrawal-span | `Blanc.V4.Headline.v4_position_kept_throughout_proved` (`Blanc/Composition/Uniswap/V4/Proof/IntegrityHeadline.lean:155`) | `thm:Blanc.V4.Headline.v4_position_kept_throughout_proved` |
| after-reading | `Blanc.V4.Headline.v4_conduct_gives_kept_proved` (`Blanc/Composition/Uniswap/V4/Proof/ConductGivesKept.lean:407`) | `thm:Blanc.V4.Headline.v4_conduct_gives_kept_proved` |
| throughout | `Blanc.V4.Headline.v4_conduct_gives_kept_throughout_proved` (`Blanc/Composition/Uniswap/V4/Proof/ConductGivesKeptThroughout.lean:245`) | `thm:Blanc.V4.Headline.v4_conduct_gives_kept_throughout_proved` |
| inside-call | `Blanc.V4.Headline.v4_conduct_gives_kept_inside_proved` (`Blanc/Composition/Uniswap/V4/Proof/ConductGivesKeptInside.lean:158`) | `thm:Blanc.V4.Headline.v4_conduct_gives_kept_inside_proved` |
| undisturbed | `Blanc.V4.Headline.v4_conduct_gives_undisturbed_proved` (`Blanc/Composition/Uniswap/V4/Proof/ConductGivesUndisturbed.lean:225`) | `thm:Blanc.V4.Headline.v4_conduct_gives_undisturbed_proved` |
| withdrawal-premise | `Blanc.V4.Headline.v4_kept_gives_left_alone_proved` (`Blanc/Composition/Uniswap/V4/Headline/Conduct.lean:506`) | `thm:Blanc.V4.Headline.v4_kept_gives_left_alone_proved` |

## USDC-Conduct

Restrictions on USDC roles preserve payment usability for the chosen recipient.

### Premises

Read the three USDC code bodies, wiring and initialization described in
[USDC backing](#usdc-backing). At the same or a later block end, USDC is
unpaused, neither PoolManager nor the recipient is blacklisted and supply is
below 2^127. The proxy admin is a plain account at the code reading and its
nonce is unchanged at call entry. The selected call starts outside any active
USDC frame. The USDC storage slots satisfy the separation conditions.

Across the intervening blocks, the transaction prefix and the attempt, the
pauser sends no pause, the blacklister targets neither account and minters
keep supply plus the requested mint below 2^127. Under these restrictions,
a call running as USDC that starts usable leaves it usable.

### Non-claims

The roles can act differently. This implication does not exclude a pause,
blacklisting or a later configuration change. It concerns usability for the
named payment, with no general guarantee of token availability.

### Evidence

| Components | Theorem | Pin |
|---|---|---|
| usability | `Blanc.V4.Headline.usdc_sends_keep_usable_proved` (`Blanc/Composition/Uniswap/V4/Usdc/Behaves.lean:18`) | `thm:Blanc.V4.Headline.usdc_sends_keep_usable_proved` |

## PositionManager-Withdrawal

An eligible owner request pays the principal at removal and fees on the whole position.

### Premises

The position has positive liquidity. The pool has no before- or after-removal
hook, and neither currency is a manager address. For a subscribed position
the fresh PoolManager reading is no later than the fresh PositionManager
reading. The proof derives the subscriber word from history. The request
decreases at most the available liquidity and takes the pair, with a bundled
unsubscribe when needed. The deadline must still hold. The recipient cannot
be either manager or address 1 or 2. A request paying the sender must name
the owner as recipient. Both principal minima must hold at removal.

For a call, the owner enters with the position as read, PoolManager locked,
no active PoolManager frame and no PositionManager request in progress.
Leave five levels of call depth beyond those needed for payment. The
position must be preserved during the call. For a transaction, read
the holding at a block end and supply the owner's signature with the nonce,
funding, fees and gas required where the transaction lands. The matching-key
version instead derives a signature for this request from the existence of
a valid secp256k1 key for the owner. Both transaction results require the
owner-side conduct over the span. All three use the state-dependent
`Lp.walkFigure`, the storage and address separation conditions, and the
zero-address restrictions in their statements.

Each token must satisfy its accounting and payment rules. Ether needs the
supply bounds and either a plain recipient or the required payment response.
For the transaction results, each side pays the rounded-down principal for
the requested amount at the removal price plus fees on the **entire**
position. Fee growth starts at the block-end reading and includes the
intervening credits.

### Non-claims

A matching key need not be in anyone's custody. No theorem here promises
transaction inclusion, a fixed gas cost or a price at submission. The call
result concerns what the call keeps on return. An outer frame can still
revert.

### Evidence

| Components | Theorem | Pin |
|---|---|---|
| owner-call | `Blanc.V4.Headline.v4_withdraws_in_call` (`Blanc/Composition/Uniswap/V4/Proof/WithdrawalCallSubscribed.lean:319`) | `thm:Blanc.V4.Headline.v4_withdraws_in_call` |
| signed-request | `Blanc.V4.Headline.v4_withdrawal_pays` (`Blanc/Composition/Uniswap/V4/Proof/WithdrawalPaysHeadline.lean:45`) | `thm:Blanc.V4.Headline.v4_withdrawal_pays` |
| matching-key | `Blanc.V4.Headline.v4_withdrawal_by_key` (`Blanc/Composition/Uniswap/V4/Proof/WithdrawalByKey.lean:30`) | `thm:Blanc.V4.Headline.v4_withdrawal_by_key` |

## ALMProxy-Withdrawal

A controller can forward the withdrawal for a position owned by ALMProxy.

### Premises

A direct call to the deployed ALMProxy runtime at its own address carries the
exact `doCall` payload for PositionManager. The sender holds the controller
role. The proxy owns the position at entry, the managers are at rest and
the [withdrawal](#positionmanager-withdrawal) restrictions on the pool,
subscription, request and deadline apply. The caller supplies the gas
specified by `Lp.proxyWalkFigure` and six levels of depth beyond those
reserved for payments.

Each matching inner request must meet the preservation, currency, minimum,
storage and zero-address conditions. Under these premises the proxy forwards
the request, returns successfully and keeps the withdrawal on return.

### Non-claims

This covers the controller call with this runtime. It does not prove who
should hold that role, the safety of arbitrary forwarded calls, or persistence
after a surrounding revert.

### Evidence

| Components | Theorem | Pin |
|---|---|---|
| controller-call | `Blanc.V4.Headline.v4_withdraws_through_alm_proxy_proved` (`Blanc/Composition/Uniswap/V4/Proof/WithdrawalViaAlmProxy.lean:164`) | `thm:Blanc.V4.Headline.v4_withdraws_through_alm_proxy_proved` |

## Implementation notes

The columns correspond to `uniswap-v4-pool-manager`,
`uniswap-v4-position-manager`, `uniswap-v4-usdc` and `alm-proxy`.
The USDC theorems specialize the token statements to the deployed proxy,
implementation and signature library. The withdrawal theorems use the
respective gas figures given above. Safe, WETH and the alternative
whole-storage argument for USDC have no proof claimed in this matrix.

[The binding file](../scripts/protocol-contract-corpus.json) names the
statement definition, proof and exact `thm:` key for each component.
The [statement files](../Blanc/Uniswap/V4/Headline/) give the full predicates.
The [static checker](../scripts/check-protocol-contract-corpus.py) checks the
matrix against those bindings, declaration sites and the
[claim roots](../scripts/claim-pin-hash/roots.tsv). The separate
[claims and claim-hash gates](../scripts/GATES.md) check the typed
applications and their dependency hashes.

The earlier six-family matrix for deposit, beacon roots, history storage,
withdrawal requests, consolidation requests and builder requests remains
in the archive at commit `e639011289b6edb1f57131d1da32f7d4f1f7b287`, with
its original checker, bindings and pins. Those results belong to that
revision.

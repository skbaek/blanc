# PositionManager in the deployed-bytecode claim map

## 5.2 PositionManager

### From a block-end reading to a signed withdrawal

**What the signed request pays.** `Blanc.V4.Headline.v4_withdrawal_pays` (`Blanc/Composition/Uniswap/V4/Proof/WithdrawalPaysHeadline.lean:45`) proves
`Blanc.V4.Headline.v4_withdrawal_pays_headline` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalPays.lean:185`) for the state-dependent gas bound
`Blanc.V4.Lp.walkFigure` (`Blanc/Composition/Uniswap/V4/Headline/GasFigure.lean:220`). Given a qualifying reading and a signed request that fits
the next transaction slot, there exists an admitted run. For that run,
subject to the conditions below, the withdrawal succeeds.

There is one retained removal. Its principal is rounded down at the price and
tick **when removal starts**. For each side, add the intervening growth
credits to the growth at the reading as a 256-bit word. Multiply the resulting
unsigned value by the liquidity **before** removal and round down after
dividing by 2¹²⁸. These fees use the whole position even on a partial
withdrawal. The recipient gets one payment per nonzero side in side order.
A successful ether call carries the specified value. For a token, the transfer must
succeed with an accepted reply and raise the recipient's balance by the exact
amount across that call. Liquidity falls by the requested amount, the
subscription flag clears and any remaining position counts fees afresh.

**What must be supplied.**

1. Both contracts were read fresh by the position reading. The reading
   fixes the owner, pool, positive liquidity and subscription flag. The pool
   permits no removal callback and neither currency is a manager address.
   The history and landing use the [manager forks](uniswap-v4-pool-manager.md).
2. The owner signs the specific EIP-1559 transaction. The recipient differs
   from both managers and addresses 1 and 2. The sender alias can only
   designate the owner. The amount fits the reading and the deadline holds.
   The fee caps, remaining block gas, transaction cap where applicable,
   account funds, sender code, nonce and intrinsic cost satisfy admission.
   The allocated execution gas covers the bound in the landing state.
3. From the reading, the owner's side leaves the position alone over the
   intervening blocks, the landing prefix and the outside calls in the attempt.
   For each currency, the balance, limit and payment conditions hold. Ether
   requires the supply bound and a plain recipient or an adequate payment
   response. The token case needs its rules and payment behavior.
   The minima must be met by principal at the attempted removal.
4. The applicable hash and caller slots stay separated and PositionManager
   receives no call from address zero over the specified span. For a
   subscribed position the manager's fresh reading comes no later than
   PositionManager's. Address zero must be codeless at the relevant
   PositionManager steps after its fresh block through the reading. The
   subscriber word follows from the history via `Blanc.V4.Proof.subscriber_set_at_block_end` (`Blanc/Composition/Uniswap/V4/Proof/SubscriberHistory.lean:790`).

**Matching key.** `Blanc.V4.Headline.v4_withdrawal_by_key` (`Blanc/Composition/Uniswap/V4/Proof/WithdrawalByKey.lean:30`) proves
`Blanc.V4.Headline.v4_withdrawal_by_key_headline` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalByKey.lean:58`). The request and transaction parameters are
fixed first. A valid secret scalar matching the owner's address gives a
signature for that transaction via `Blanc.V4.Headline.Lp.exists_signsFor` (`Blanc/Composition/Uniswap/V4/Proof/WithdrawalByKey.lean:18`). The fee and gas
checks are independent of the signature fields. The same payment conditions
then apply to the resulting run. Signature existence establishes neither
key custody nor inclusion. The proof uses fixed nonce witnesses. **Never use
those nonces to sign a real transaction.** The signed-request result still
applies to every qualifying signature, including one supplied independently.

### Call boundary

`Blanc.V4.Headline.v4_withdraws_in_call` (`Blanc/Composition/Uniswap/V4/Proof/WithdrawalCallSubscribed.lean:319`) proves `Blanc.V4.Headline.v4_withdraws_in_call_headline` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalCall.lean:484`) at the same
gas bound. Here an owner makes a plain, nonstatic, zero-value call already
tried in the next admitted transaction. The request must fit the holding and
deadline, with the payment depth plus five levels available. PoolManager is
locked with no active frame and PositionManager has no request in progress.
Inside the attempt the position must remain protected during outside calls,
the currencies must behave, the minima must hold and the specified caller
and slot restrictions apply. For a subscription, the zero-address code
condition extends across the landing prefix to call entry and no prior
PositionManager step in the call prefix may have caller zero.
`Blanc.V4.Proof.subscriber_set_at_call` (`Blanc/Composition/Uniswap/V4/Proof/SubscriberHistoryCall.lean:1112`) derives the subscriber word at entry. The retained
payment is measured at this call's return. An enclosing caller can still
revert.

### What protects the position?

Authority is read at the start of the relevant interval. No successful
request from an authorized account may name this position, no successful
request from the owner may set an operator, and no permit for the position
or permit-for-all for the owner may be accepted from any sender. The
block-end integrity results require an existing owner and nonzero tick
spacing, fresh contracts, zero-caller exclusion after the reading and the
specified slot separation. The in-transaction results use the withdrawal
reading and the corresponding span or call premises.

| Interval | Statement and proof | Consequence |
|---|---|---|
| Later blocks | `Blanc.V4.Headline.v4_conduct_gives_kept` (`Blanc/Composition/Uniswap/V4/Headline/Conduct.lean:283`) and `Blanc.V4.Headline.v4_conduct_gives_kept_proved` (`Blanc/Composition/Uniswap/V4/Proof/ConductGivesKept.lean:407`) | Owner-side conduct supplies the preservation premise. |
| Later blocks | `Blanc.V4.Headline.v4_position_kept_headline` (`Blanc/Composition/Uniswap/V4/Headline/Integrity.lean:373`) and `Blanc.V4.Headline.v4_position_kept` (`Blanc/Composition/Uniswap/V4/Proof/IntegrityHeadline.lean:148`) | The position record, ownership, liquidity, fee snapshots and subscriber data persist. Authority for the covered accounts cannot expand. |
| Later pool operations | `Blanc.V4.Headline.v4_conduct_gives_undisturbed` (`Blanc/Composition/Uniswap/V4/Headline/Conduct.lean:445`) and `Blanc.V4.Headline.v4_conduct_gives_undisturbed_proved` (`Blanc/Composition/Uniswap/V4/Proof/ConductGivesUndisturbed.lean:225`) | No effective liquidity call disturbs this position. |
| Through the attempt | `Blanc.V4.Headline.v4_conduct_gives_kept_throughout` (`Blanc/Composition/Uniswap/V4/Headline/Conduct.lean:345`) and `Blanc.V4.Headline.v4_conduct_gives_kept_throughout_proved` (`Blanc/Composition/Uniswap/V4/Proof/ConductGivesKeptThroughout.lean:245`) | Conduct gives preservation over the withdrawal span. |
| Through the attempt | `Blanc.V4.Headline.v4_position_kept_throughout` (`Blanc/Composition/Uniswap/V4/Headline/Integrity.lean:559`) and `Blanc.V4.Headline.v4_position_kept_throughout_proved` (`Blanc/Composition/Uniswap/V4/Proof/IntegrityHeadline.lean:155`) | The integrity conclusion covers the prefix and outside calls. |
| Through the attempt | `Blanc.V4.Headline.v4_kept_gives_left_alone` (`Blanc/Composition/Uniswap/V4/Headline/Conduct.lean:496`) and `Blanc.V4.Headline.v4_kept_gives_left_alone_proved` (`Blanc/Composition/Uniswap/V4/Headline/Conduct.lean:506`) | This conclusion implies both the before and inside conditions. |
| Inside a call | `Blanc.V4.Headline.v4_conduct_gives_kept_inside` (`Blanc/Composition/Uniswap/V4/Headline/Conduct.lean:407`) and `Blanc.V4.Headline.v4_conduct_gives_kept_inside_proved` (`Blanc/Composition/Uniswap/V4/Proof/ConductGivesKeptInside.lean:158`) | Conduct in outside code supplies the call-level preservation condition. |

For a covered operator, `Blanc.V4.Proof.operator_granted_since_deployment` (`Blanc/Composition/Uniswap/V4/Proof/OperatorHistory.lean:244`) identifies a
matching grant after the fresh block and through the reading. That grant can
predate the mint or an ownership change.

### Successful additions and removals

These theorems start with a **successful** request retained in a later
block. Each request contains a single
liquidity action surrounded only by settling actions. They cover the
unlocking and already-unlocked entries with encoded length below 2³²,
fresh contracts and the specified separation conditions.

- `Blanc.V4.Proof.v4_adds_as_asked_owners_closed` (`Blanc/Composition/Uniswap/V4/Proof/AsAskedOwnersClosed.lean:68`) proves `Blanc.V4.Headline.v4_adds_as_asked_headline` (`Blanc/Composition/Uniswap/V4/Headline/IntegrityAdditions.lean:431`).
  Minting or increasing adds the requested liquidity. The single liquidity
  call uses the specified pool, range, salt and amount. Net charges respect
  the maxima including any hook share. If the hook cannot take a
  share, the charge equals principal rounded up. The manager must hold no
  liquidity for PositionManager at the latter's fresh block. No zero caller
  may reach PositionManager after that block. Minting also needs the filed
  pool key under the 200-bit prefix to be absent or the requested key.
- `Blanc.V4.Proof.v4_removes_as_asked_closed` (`Blanc/Composition/Uniswap/V4/Proof/AsAskedOwnersClosed.lean:63`) proves `Blanc.V4.Headline.v4_removes_as_asked_headline` (`Blanc/Composition/Uniswap/V4/Headline/IntegrityRemovals.lean:241`).
  With a nonzero sender, the decrease uses the requested pool, range, salt
  and amount, preserves the owner and respects the credit minima including any hook share. When
  the return-delta permission is clear the net credit equals principal
  rounded down. This result ends at the credit.

### Conditional application

`Blanc.V4.Witness.Acceptance.payment_tx115_of_creation` (`Blanc/Composition/Uniswap/V4/Exec/AcceptanceFromCreation.lean:67`) applies the **recorded signature** to position
484266 in transaction 115 of block 26,505,970. Its conclusion includes
`Blanc.V4.Witness.Acceptance.BothPayments` (`Blanc/Composition/Uniswap/V4/Exec/AcceptanceAmounts.lean:26`) in the retained execution.

| Order | Currency | Amount in base units |
|---|---|---:|
| 1 | Ether | 1,206,506,822,981,513,460 |
| 2 | USDC | 36,466,184 |

This application still requires a single linked history for both deployments,
the [USDC readings and traffic](uniswap-v4-usdc.md), the position reading,
the landing prefix and the observed run. It also takes the specified
conduct, sender, gas, ether, separation and removal observations. Some
history premises quantify over execution frames. A traced prestate alone
cannot establish those premises.

## Artifacts

The certificate identifies the deployed runtime. The table's last two
columns refer only to creation data in the lift certificate. The fresh
reading in the history is a separate requirement.

| Contract | Address | Runtime bytes | Keccak-256 codehash | Creation transaction | Block |
|---|---|---|---|---|---|
| PositionManager | 0xbd216513d74c8cf14cf4747e6aaa6420ff64ee9e | 23,877 | 0x77e36c08b19959a30dde46dec9abe6208e371ff2f56884a56fe1e1a53615528b | not recorded | — |

## Summary matrix

| Result | Scope | Required facts |
|---|---|---|
| Signed withdrawal | Next transaction in the specified block prefix | Reading and signed request, then conduct, currencies, minima and separation for its run |
| Matching key | Same transaction and payment result | Matching scalar and signature-independent cost checks, then the same run conditions |
| Owner call | Through call return | Ready position, funded request, currency and inside conditions |
| Integrity | Block ends, withdrawal span or outside code | Authority, conduct, slot and caller restrictions for that interval |
| Mint, increase or decrease | Successful request | Qualifying action sequence, layout, caller and history conditions |
| Recorded transaction | Conditional application | One history, execution and all listed observations together |

## Disclosures and limits

No theorem here promises transaction inclusion or a fixed gas price.
The gas figure is a sufficient execution budget for the specified request.
A payment to a contract need not remain there after the call. The
successful-action results do not establish Permit2 behavior or final
settlement. They leave burns and other request encodings outside their
scope. This page makes no Safe or WETH claim. The application does
not certify the full mainnet history.

## Named premises and definitions

| Name | Declaration | Role |
|---|---|---|
| `ContractsInPlaceBy` | `Blanc.V4.Headline.ContractsInPlaceBy` (`Blanc/Composition/Uniswap/V4/Headline/Withdrawal.lean:452`) | Both fresh readings occur by the position reading. |
| `FreshPosm` | `Blanc.V4.Headline.FreshPosm` (`Blanc/Composition/Uniswap/V4/Headline/Withdrawal.lean:421`) | Installed runtime with all storage zero except possibly the name, symbol and next token number. |
| `ReadForPayment` | `Blanc.V4.Headline.ReadForPayment` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalPays.lean:138`) | The block-end holding, covered pool and conditional ordering of fresh readings. |
| `BlockInProgress` | `Blanc.V4.Headline.BlockInProgress` (`Blanc/Composition/Uniswap/V4/Headline/Withdrawal.lean:115`) | System operations and earlier transactions ran in order from the history tip. |
| `SendsWith` | `Blanc.V4.Headline.Lp.SendsWith` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalTx.lean:198`) | A fitting request, recovered owner, admission costs and execution budget. |
| `CanSendByKey` | `Blanc.V4.Headline.Lp.CanSendByKey` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalByKey.lean:37`) | Matching scalar and the same cost checks using placeholder signature fields. |
| `IsEoa` | `Blanc.Chain.Secp256k1.IsEoa` (`Blanc/Chain/Secp256k1/Recover.lean:54`) | A scalar strictly between zero and the curve order with the specified address. |
| `OwnersSideQuietThroughoutAt` | `Blanc.V4.Headline.OwnersSideQuietThroughoutAt` (`Blanc/Composition/Uniswap/V4/Headline/Conduct.lean:235`) | Owner-side restrictions at each part of the withdrawal span. |
| `CurrenciesBehave` | `Blanc.V4.Headline.CurrenciesBehave` (`Blanc/Composition/Uniswap/V4/Headline/Withdrawal.lean:977`) | Ether or token obligations at each side of the pool. |
| `MinimaMet` | `Blanc.V4.Headline.MinimaMet` (`Blanc/Composition/Uniswap/V4/Headline/Withdrawal.lean:888`) | The principal covers both requested minima at each attempted liquidity call. |
| `SpanVirtuallyCertain` | `Blanc.V4.Headline.SpanVirtuallyCertain` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalPays.lean:128`) | Zero-caller, hash and caller-slot conditions plus the conditional code restriction. |
| `Withdrawn` | `Blanc.V4.Headline.Withdrawn` (`Blanc/Composition/Uniswap/V4/Headline/Withdrawal.lean:1066`) | The transaction runs and retains the successful withdrawal. |
| `PaidFromReading` | `Blanc.V4.Headline.PaidFromReading` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalPays.lean:103`) | The exact growth and principal decomposition from the reading to the single removal. |
| `ReadForCall` | `Blanc.V4.Headline.ReadForCall` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalCall.lean:390`) | Forks, fresh readings and their order for the subscribed case. |
| `ReadyAt` | `Blanc.V4.Headline.ReadyAt` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalCall.lean:272`) | Holding, owner, locked manager, no pending request and no active manager frame. |
| `CertainInside` | `Blanc.V4.Headline.CertainInside` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalCall.lean:376`) | Caller and slot assumptions over the call, with prefix conditions for subscriptions. |
| `KeptAsReadInside` | `Blanc.V4.Headline.KeptAsReadInside` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalCall.lean:328`) | Protection of the position during outside calls. |
| `KeptAfter` | `Blanc.V4.Headline.KeptAfter` (`Blanc/Composition/Uniswap/V4/Headline/Integrity.lean:288`) | Protection over later blocks, with permit and zero-caller restrictions. |
| `ManagerEmptyForPosmAt` | `Blanc.V4.Headline.ManagerEmptyForPosmAt` (`Blanc/Composition/Uniswap/V4/Headline/ManagerEmptyForPosm.lean:29`) | Every pool, range and salt under PositionManager starts with zero liquidity. |
| `AdditionCertain` | `Blanc.V4.Headline.AdditionCertain` (`Blanc/Composition/Uniswap/V4/Headline/IntegrityAdditions.lean:382`) | Caller, filed-key and slot conditions on an addition. |
| `SignsFor` | `Blanc.V4.Headline.Lp.SignsFor` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalTx.lean:94`) | Jaune recovers the owner under the landing chain ID. |
| `CanPay` | `Blanc.V4.Headline.Lp.CanPay` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalTx.lean:147`) | Fee, account, intrinsic gas and remaining block capacity checks. |
| `CoversGasFor` | `Blanc.V4.Headline.Lp.CoversGasFor` (`Blanc/Composition/Uniswap/V4/Headline/WithdrawalTx.lean:166`) | Allocated execution gas covers the state-dependent walk bound. |
| `PaidAsOwedAt` | `Blanc.V4.Headline.PaidAsOwedAt` (`Blanc/Composition/Uniswap/V4/Headline/Withdrawal.lean:1026`) | Exact payment for each owed side in order. |

## Uses of the shared API

The signature step uses `Blanc.Chain.Secp256k1.exists_eip1559_signature` (`Blanc/Chain/Secp256k1/Signing.lean:38`) for the
fixed chain ID and transaction template. The runtime lift
`Blanc.Lift.UniswapV4.PositionManager.lift` (`Blanc/Lift/UniswapV4/PositionManager/Lift.lean:17`) applies `Blanc.Lift.lift_sound_located_checked` (`Blanc/Lift/Sound.lean:1491`)
to a frame entering at program counter zero that stops or reverts.

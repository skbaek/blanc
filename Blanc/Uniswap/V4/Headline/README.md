# Uniswap v4: the statements, and where each stands

This directory holds every current statement of the Uniswap v4 goal, one file per subject. It is
the only place they are stated. The vocabulary they read is in the files beside this directory
(`Layout.lean`, `Ledger.lean`, `Solvency.lean`, `FeeAccrual.lean`, `RuleBook.lean`,
`Withdrawal.lean`); proofs are in `Proof/`.

Proof work resumed on 2026-12-10, on WSL, by the user's direction. A proof starts only on a statement
the user has approved. A proof that a statement change breaks is listed here until it is repaired.

| Statement | File | Standing | Proof |
|---|---|---|---|
| `v4_solvent_ether_headline` | `Solvency.lean` | approved 2026-12-04; shown as an enabling result; binders named on 2026-12-10 (change 1 below) | `Proof/SolvencyEtherProof.lean` (`v4_solvent_ether_headline_native`), builds |
| `v4_solvent_given_honesty` | `Solvency.lean` | internal step | `Proof/SolvencyTokenProof.lean` (`v4_solvent_given_honesty_native`), builds |
| `v4_solvent_by_rules_headline` | `SolvencyByRules.lean` | approved 2026-12-04; restructured 2026-12-07 without change of meaning; shown as an enabling result; changes 1 to 3 below | `Proof/SolvencyByRulesCallProof.lean` (`v4_solvent_by_rules_headline_native`), ported to the restructured definitions, builds |
| `v4_fee_growth_accrues`, `v4_fees_accrue_by_range` | `FeeAccrual.lean` | internal steps | `Proof/FeeAccrualProof.lean` (`v4_fee_growth_accrues_native`) and `Proof/FeeAccrualCallBooks.lean` (`v4_fees_accrue_by_range_native`), build |
| `v4_fees_owed_headline` | `FeesOwed.lean` | approved 2026-12-05; changes 4 and 5 below; put through the situated-reasoner test on 2026-12-10: alone it gives a reader only the step from one moment to the next | `Proof/FeesOwedProof.lean` (`v4_fees_owed_headline_native`), builds |
| `v4_fees_accrue_undisturbed` | `FeesOwed.lean` | Approved 2026-12-12. From a block-end reading to a later moment, liquidity stays fixed and the intervening credits add to accrued growth while no liquidity call on the position takes effect. | [`v4_fees_accrue_undisturbed_native`](../Proof/FeesAccrueUndisturbedClosed.lean) |
| `v4_withdraws_headline` | deleted 2026-12-12 (was `WithdrawalTx.lean`) | demoted and deleted by the user's decision of 2026-12-11: the pays form (`v4_withdrawal_pays_headline`, below) is the only transaction-level withdrawal headline. Nothing but its own axiom row and surface check used it; its proof's composition is now the pays proof's. The transaction's definitions (`Lp.withdrawalTx`, `Lp.SendsWith`, `KeptAsReadThroughout`, `CallersApartThroughout`) stay in `WithdrawalTx.lean`. | none (was `v4_withdraws`, `Proof/WithdrawalHeadline.lean`, Blanc 643f8a6af) |
| `weth_behaves` | `TokenTheorems.lean` | first draft, restated on 2026-12-10 with the token's code as a parameter. **False as first drafted** (second review, point 6). Countercase: WETH's `withdraw` lowers its caller's balance and then pays the caller by a call; the statement does not fix the code at the manager's address, so take that address as the caller and `c` as the paying call. The debit lies in `c.before`, where no use of the token is recorded, and rule 2 fails. **Repaired on 2026-12-10**: it is for a call not made inside a use of WETH (`TriedOutside`). Rule 13 checks: below. Awaits the user's review | none; WETH's code is not in the tree |
| `usdc_behaves` | `TokenTheorems.lean` | first draft, restated on 2026-12-10, as above. **False as first drafted** (second review, point 6). Countercase: take `c` to be the proxy's delegate call into its implementation during the manager's own `transfer`. A delegate call opens no use of the token, so the manager's balance falls inside `c` with no use recorded, and rule 2 fails. It also left unread the `SignatureChecker` library its implementation delegate-calls, and its premise on the wiring fixed only a call's two ends (point 7). **Repaired on 2026-12-10**: `TriedOutside`; `UsdcRead` fixes the library's bytes (a third code parameter); the wiring premise is replaced by `UsdcAdminSilent` (the admin has no code at the end of block `freshAt` and the same nonce where the call starts). The premise that no role pauses, blacklists or over-mints stays, as `UsdcKeptUsable`: without it the statement is false. Rule 13 checks: below. Awaits the user's review | none; USDC's code is not in the tree |
| `v4_withdraws_in_call_headline` | `WithdrawalCall.lean` | first draft, 2026-12-10: a call carrying the request, anywhere in a transaction, with a deadline that has not passed; an enabling result for the `ALMProxy` withdrawal (the Safe's is parked, goal `blanc-uniswap-v4-safe-holder-v1`). **Changed on 2026-12-10 by the second review** (points 1 and 10): the caller is the position's owner, and no frame of the manager is in progress where the call is made (`ReadyAt`, parts 3 and 6 as numbered since 2026-12-11; `NoFrameInProgress`). The draft was false for a caller that is approved but not the owner. Rule 13 checks: below. Awaits the user's review 2026-12-11, D1 (B): widened to the interface's requests (`Ask` deadline/minima/alias; `RecipientFits`, `NotPastIn`, `MinimaMet`); the canonical request is `requestOf_canonical`. Awaits the user's re-review. 2026-12-11 (Mac holder pass, to the transaction statement's form): `ReadyAt` also reads the subscriber's word where the call starts (`SubscriberSetAt`, part 2); the conduct inside the call is `KeptAsReadInside` (the transaction statement's `KeptAsReadThroughout` read over what outside code does inside the call: `KeptBy` and `NoPermitAccepted` for the world the call starts in), in place of `LeftAloneInside`; `NoCallFromZero` stays; the hash premises are `CallSlotsApart` (`WithdrawalSlotsApart` and the callers' `CallersApartInside`).. After WSL's review of that pass (2026-12-11): one kind per premise, nine parts with the conclusion: `ReadForCall` (read), `TriedInNext`, `Asks`, `ReadyAt`, the conduct `KeptAsReadInside`, `CurrenciesBehave`, the minima `MinimaMet`, and one virtually certain premise `CertainInside` (`NoCallFromZero`, `WithdrawalSlotsApart`, `CallersApartInside`), in place of `TriedAsAsked` and `CallSlotsApart`; the hash premises read the call's hash list `callHashed` (`didSoFar landing ++ c.before ++ [c.made.attempt]`, the transaction statement's list for its own call, `callHashed_ownCall`), not everything the transaction tried; `KeptAsReadInside` follows from what the owner's side sends by `v4_conduct_gives_kept_inside` (`Conduct.lean`, proved: `v4_conduct_gives_kept_inside_proved`). Awaits the user's re-review. 2026-12-11 (cross-family review, item 14): `IsPlainCallTo` also asks that the call is a call, not a creation (`kind = .call`), as `PaysEther`, `PaysToken` and `SentByManagerCode` do. | none |
| `v4_withdraws_through_safe` | `WithdrawalVia.lean` | first draft, restated on 2026-12-10 for a reader at a block's end: a transaction to a Safe 1.4.1 that owns the position. The comment on its conduct premise (`SafeSideConduct`) was corrected on 2026-12-10 (second review, point 3): owners who execute no other Safe transaction settle the Safe's own part, not that of an address or operator the Safe approved earlier. The statement's text is unchanged 2026-12-11, D1 (B): widened to the interface's requests (`Ask` deadline/minima/alias; `RecipientFits`, `NotPastIn`, `MinimaMet`); the canonical request is `requestOf_canonical`. **Parked by the user on 2026-12-11**: no longer an outcome or a completion condition of this goal; the draft stays as the starting point of the parked goal `blanc-uniswap-v4-safe-holder-v1`. The holder pass of 2026-12-11 left it unchanged (it still asks `UntouchedInside`). | none; the Safe's code is a parameter |
| `v4_withdraws_through_alm_proxy` | `WithdrawalVia.lean` | A controller calls `ALMProxy.doCall` for a position the proxy owns. The call uses the deployed runtime at the proxy’s own address (D1, 2026-12-12). The proof derives entry, forwards the exact request and shows that the proxy keeps the withdrawal on return, with or without a subscriber. The gas figure includes the proxy’s work and the 63/64 forwarding rule. | [`v4_withdraws_through_alm_proxy_proved`](../Proof/WithdrawalViaAlmProxy.lean) at `Lp.proxyWalkFigure` |
| `v4_position_kept_headline` | `Integrity.lean` | first draft, 2026-12-10: a position read at a block's end stays as read, and nobody new may act on it, while the accounts that may act on it at the reading leave it alone and let nobody in. **The user chose it on 2026-12-10** in place of the two statements first drafted (`v4_position_untouched_headline`, `v4_no_new_actor_headline`), which are removed. **Its second conclusion was false as first drafted** (re-entrant `safeTransferFrom`, shown by execution). **Repaired on 2026-12-10** (second review, point 2; repair (b)): the conduct premise `KeptBy` has a third part, about every call nested in a call of the owner's side. `Exec/WitnessIntegrity.lean` shows the repaired premise false on the trace that refuted the draft, and true on an honest run. **Its signature premise was narrowed on 2026-12-10** (follow-up, point 1 below): `NoPermitAccepted` counts a permit for this position and a permit-for-all for its owner, where the draft counted every signature by the owner. The premise is weaker and the statement says more. **Its zero-address premise was widened on 2026-12-10 by the user's decision** (rule 13 checks: "The zero address before the reading", below): `KeptAfter` asks no call from the zero address from the block after `posmFreshAt` on, where it asked it after `readAt`, and a new hash premise, `PastCallersSlotsApart`, keeps the zero address's operator words apart for whoever called the position manager between `posmFreshAt` and the reading. Rule 13 checks: below. The repaired text awaits the user's review | none |
| `v4_position_kept_throughout` | `Integrity.lean` | **new, 2026-12-10** (follow-up, point 2 below): the companion of the statement above. Integrity's premises and its conclusion, read over the span the withdrawal statement's conduct premises read: the blocks after the reading, the block in progress up to the withdrawal, and what outside code does inside the withdrawal. It concludes that the position is as read where the withdrawal's transaction starts, that nobody new may act on it there or wherever a call of the span starts, and that whoever may act on it when their call starts leaves it the same (`ClosedAndSameThroughout`). **Its zero-address premise was widened on 2026-12-10 with the headline's**: `NoCallFromZeroThroughout` is read from `posmFreshAt` (in place of `readAt`), and it takes `PastCallersSlotsApart`. Rule 13 checks: below. **Awaits the user's review**; whether it stands as part of the integrity headline or as a headline of its own is the user's (D1) | none |
| `v4_conduct_gives_kept`, `v4_conduct_gives_kept_throughout`, `v4_conduct_gives_kept_inside`, `v4_conduct_gives_undisturbed` | `Conduct.lean` | new, 2026-12-10 (second review, point 3): the one conduct premise about what the owner's side sends (`OwnersSideSendsNothing`: no request that names the position, no operator named by the owner, no permit for the position or permit-for-all for its owner accepted) is stated to give integrity's whole conduct premise (`KeptAfter`; until the follow-up of 2026-12-10 it gave `KeptBy` only), `LeftAloneThroughout` and `Undisturbed`, each over the span its statement reads. Lemma statements, as `def … : Prop`. Rule 13 checks: below. **Widened on 2026-12-10 with integrity's zero-address premise**: each takes no call from the zero address from `posmFreshAt` on and `PastCallersSlotsApart`, where it restates integrity's premises, and `v4_conduct_gives_kept` concludes `KeptAfter` in its widened form. **Await the user's review**. On 2026-12-11 `v4_conduct_gives_kept_throughout` (integrity's `KeptThroughout` over the withdrawal's span, which gives the withdrawal statement's `KeptAsReadThroughout` by `keptAsReadThroughout_of_keptThroughout`) replaced `v4_conduct_gives_left_alone`, and `v4_conduct_gives_kept_inside` was added for the call statement's `KeptAsReadInside`. **Finding 7, approved by the user on 2026-12-11**: parts 1 and 2 of `OwnersSideSendsNothing` count only a request that succeeded (`succeeded made.result = true`); part 3 is unchanged | all four proved: `v4_conduct_gives_kept_proved` (`Proof/ConductGivesKept.lean`), `v4_conduct_gives_kept_throughout_proved` (`Proof/ConductGivesKeptThroughout.lean`), `v4_conduct_gives_kept_inside_proved` (`Proof/ConductGivesKeptInside.lean`), `v4_conduct_gives_undisturbed_proved` (`Proof/ConductGivesUndisturbed.lean`). The signature part is `noPermitAccepted_of_ownersSideSendsNothing` |
| `v4_kept_gives_left_alone` | `Conduct.lean` | 2026-12-10 (second review, point 2; the acceptance test "the chain connects"). **Restated on 2026-12-10** (follow-up, point 2 below): integrity's conclusion over the withdrawal's span (`ClosedAndSameThroughout`, the conclusion of `v4_position_kept_throughout`) gives `LeftAloneBefore` and `LeftAloneInside` exactly. It takes no other premise. As first stated it took integrity's premises over the span. **Awaits the user's review** | proved in `Conduct.lean` (`v4_kept_gives_left_alone_proved`): a step of logic, since the conclusion says of each call more than the withdrawal asks |
| `v4_removes_as_asked_headline` | `IntegrityRemovals.lean` | **new headline**, first draft, 2026-12-10 (second review, point 4): integrity's first clause for a removal, the twin of the statement for additions. Every call that carries a named decrease (amount, minima, hook data, settling actions around it) to the position manager and succeeds asked the manager once for exactly this position's pool, range, salt and amount; the credit net of fees is at least the minima (exactly the specification's amount when the hook can take no share); the fees owed are reported in full and, if liquidity remains, count afresh; the position is in the same pool and range, lower by exactly the amount, with the same owner. Any pool, any hook. It does not say who is paid: the settling actions decide. Rule 13 checks: below. **Awaits the user's approval (D1)** | none |
| `v4_withdrawal_pays_headline` | `WithdrawalPays.lean` | **new headline**, first draft, 2026-12-10 (second review, point 8): the provider's corollary. From a reading of the position at a block's end and the one conduct premise, the owner's withdrawal runs and pays, on each side, the principal for the amount at the removal plus the growth read and the growth credited since, times the liquidity read. The pool's moments are continued through the block in progress and the withdrawal's own transaction (`momentsThrough`). Rule 13 checks: below. **Awaits the user's approval (D1)** 2026-12-11, D1 (B): widened to the interface's requests (`Ask` deadline/minima/alias; `RecipientFits`, `NotPastIn`, `MinimaMet`); the canonical request is `requestOf_canonical`. Awaits the user's re-review. 2026-12-12: the only transaction-level withdrawal headline (the user's decision of 2026-12-11). | **proved** at the walks' gas figure: `v4_withdrawal_pays : v4_withdrawal_pays_headline Lp.walkFigure`, `Proof/WithdrawalPaysHeadline.lean` |
| `v4_adds_as_asked_headline` | `IntegrityAdditions.lean` | first draft, 2026-12-10: integrity's first clause, "a move does what it asks", for the two additions (a minting, an increase). Every call that carries a named addition request to the position manager and succeeds asked the manager once for exactly the position and the figure named, kept the charge within the maxima named (the hook's share included), reported the fees owed in full and counted them afresh, and left the position in the pool and range named, higher by exactly the figure, held by the owner named. An increase of figure zero (fee collection) is included, as a choice for the user. Repaired the same day after an independent review. Drafted on the present vocabulary, the payment (settling actions, Permit2) outside it, as the user decided that day. **Premises changed 2026-12-11** by two user decisions: the state premise `ManagerEmptyForPosmAt` (the manager holds no liquidity under the position manager at the end of block `posmFreshAt`, read by an account proof; `ManagerEmptyForPosm.lean`), and, in place of the call's own sender being nonzero, "no call reaches the position manager from the zero address in any block after `posmFreshAt`" ("Yes, add it", 2026-12-11T19:52Z). The three virtually certain premises are bundled as `AdditionCertain`, so the statement has nine parts. Not proved | none |

The following facts concern the history behind a reading. A single state at the end of a block
cannot establish how that state arose.

| Fact | Used by | State |
|---|---|---|
| Before the block it is read fresh at, nothing acted as the manager but its creation code and its runtime | rule 1 of `v4_solvent_by_rules_headline`, through the token theorems | the manager's creation is walked and proved over the earlier point list (`Creation.lean`); not restated |
| Over a token's whole life, an allowance from an owner arises only by that owner's call or signature, and its balances are covered | `usdc_behaves` (`UsdcFromCreation`), `weth_behaves` (`WethGiven`) | not stated; for USDC it spans four implementations |
| An operator at the reading was granted authority by the owner’s `setApprovalForAll` or by a `permitForAll` the position manager accepted for that owner and operator. | Who may act on a position at a reading (`v4_position_kept_headline`) | [`operator_granted_since_deployment`](../Proof/OperatorHistory.lean) proves a matching grant occurs in the committed calls since the fresh reading. The grant can predate the mint or a change of owner. |

## Reading a position and following the withdrawal

A block boundary supplies a persistent `State`. Both `Moment.blockEnd` and the initial
reading of `PaidFromReading` take that state directly. At a pool operation, `Moment.state`
selects the state where the operation reads the pool. Only operations that took effect
contribute to the interval. At a rollback the accounting proof uses the restored state.

`contractCalls` lists calls in execution order, including calls out to other code. It stops
at each such call. The theorem `contractCalls_eq` identifies this list with the calls
selected by `callsAmong (ownCalls items)`. For example, `attempted_removal_of_kept`
uses the identity to find the original call and starting state of a retained removal.

`Lp.SignsFor`, `Lp.CanPay` and `Lp.CoversGasFor` use the same signature for the chosen
transaction. In the example for position 484266, `payment_tx115_of_creation` uses one
numbered history for USDC and both deployments. Its conclusion includes both payments
in order. The historical readings and USDC behavior are premises of that proof.

## What the independent review of 2026-12-10 changed

The review is in the goal store (`reports/v4-independent-review-20261210.md`), with the verdict the
user accepted and what was applied (`reports/v4-review-verdict-20261210.md`).

False as written, repaired: a position could be read before its contract existed
(`ContractsInPlaceBy`); the position manager's storage was unconstrained (`FreshPosm`); the token
theorems concluded for an execution tied to nothing (`TriedInNext`); WETH's backing could wrap
before the landing (`EtherFits`); USDC with recipient zero. Unprovable as written, repaired: code
named by hash (now a parameter); a block in progress without its gas limit bound.

Restated for a reader at a block's end: the Safe statement, with signature recovery in place and a
hash premise for the Safe's own storage. Stated once where there were two: what is asked of a
currency and inside the call (shared by the transaction and call statements); the hash premise
(`AccountSlotsApart`, for any account); what a call credits (`callCredits`); `selModifyLiquidity`.

Added, from the two derivations written on 2026-12-10 (goal store,
`reports/v4-fees-owed-situated-test-20261210.md` and `reports/v4-integrity-situated-test-20261210.md`):
`v4_fees_accrue_undisturbed` with its proof, and `v4_position_kept_headline`, which the user then
chose as the integrity statement. The two integrity statements drafted before it are removed.

**Changes to text the user had approved, each without change of meaning, for the user to see:**

1. The binders of the two solvency statements are named and commented (`freshAt`, `later`, `seen`,
   `book`).
2. The position fee statements use `ManagerHashesApart hist position.readPre`. In `Solvency.lean`,
   `managerHashesApart_iff` proves equivalence to `NoSlotCollision hist position.readPre.toFinset`.
   Both check the manager's hashes, the listed reads and the constants with `SlotsApart`.
   For withdrawal, `managerPositionWords` starts from the same position reads and adds both
   currencies' fee slots, the position manager's delta slots and the two bitmap words.
   `ManagerSlotsApartState` includes the constants and the hashes from the history and the run.
   For `v4_fees_accrue_by_range`, the four listed preimages are the pool identifier,
   the pool storage key and the lower and upper tick keys.
3. `SolvencyByRules.lean` uses the vocabulary's `RuleBook` in place of a copy.
4. The binders of `v4_fees_owed_headline` are named and commented (`position`, `freshAt`, `place`,
   `moment`, `call`).
5. `positionsView` is split into `heldAt`, `liquidityInRange`, `liquidityUsing`, `liquidityNet` and
   `usedTicksWord`; `itemCredits` and the fees-owed statement share `callCredits`, read where
   `readsPoolIn` says.

## What the second review of 2026-12-10 changed

The review and the verdict the user accepted are in the goal store
(`reports/v4-second-review-20261210.md`, `reports/v4-second-review-verdict-20261210.md`). Its
decisions are applied here in the verdict's order. Each changed statement awaits the user's review
in the form these changes leave it in.

**Applied (points 1, 5 and 10):**

1. `v4_withdraws_in_call_headline` is for the position's owner. `ReadyAt` asks `caller = held.owner`
   in place of `Lp.ApprovedOrOwner`. The `ALMProxy` statement uses the same `ReadyAt`, so it is for
   a position `ALMProxy` owns.
2. Both exclude a call made while a frame of the manager is in progress (`NoFrameInProgress manager`,
   part 6 of `ReadyAt` as numbered since 2026-12-11): every instruction that a call still running had executed, read from
   `CallTried.before`, ran as another account. `ReadyAt` now takes the call, not the world it
   starts in.
3. `WithdrawnThrough` (the `ALMProxy` conclusion) reads `everywhere [outer.made.kept]`, the calls
   kept through the return of the proxy's call, in the form of the Safe statement's
   `WithdrawnThroughTx`.
4. The two token theorems are marked false as drafted (rows above). Their repair is point 6.

**Rule 13 checks on the changed statements** (goal section 4.1, rule 13; "n/a" where the statement
has nothing of the kind):

| Check | `v4_withdraws_in_call_headline` | `v4_withdraws_through_alm_proxy` |
|---|---|---|
| Each contract whose storage a premise reads is read fresh no later than the reading | yes: `ContractsInPlace` reads both fresh at blocks of the history, and the position is read where the call starts, after the history | the same. `ALMProxy`'s role word is read where the call starts, in the world the code reads it in, and not at a past block |
| A call under a universal quantifier is tied to its block | yes: `TriedInNext` | yes: `TriedInNext` |
| Code is named by its bytes | yes: `Lp.RunsPosm`, `FreshAtBlockEnd` | yes: the callee's code is compared with `almProxyCode`, the deployed runtime, checked against the recorded hash (since 2026-12-11; before, a parameter `code`) |
| Each contract whose mappings the proof reads has a hash premise | yes: `WithdrawalSlotsApart` (manager, position manager) | yes for the two contracts. None for `ALMProxy`'s role mapping: its one word is read in the world the premise reads it in |
| A precompile address carries no delegation | n/a | n/a |
| The block in progress has its gas limit bound | yes: `BlockInProgress.gasLimit_lt` | yes |
| A premise on a call's two ends is not used where the conclusion reads inside | `ReadyAt` is read where the call starts only. The owner cannot lose its standing between that reading and the decrease: `KeptAsReadInside` (since 2026-12-11; `LeftAloneInside` before) keeps the position the same across each call of an account that may act on it, and lets nobody new in, and the position manager's own code reads the owner between those calls, never inside one. It is the transaction statement's conduct premise, read over the call; what the owner's side sends gives it by `v4_conduct_gives_kept_inside` (proved, `v4_conduct_gives_kept_inside_proved`; rule 17) | the same, of each call the proxy makes to the position manager (`ForEachRequest`); asked in outcome form, since the inner call's `ReadyAt`, which the connector needs, follows from the outer one only through the proxy's code |
| Tested on a call deep inside outside code | a call from a hook that `initialize` calls, or from a token that `collectProtocolFees` calls or `sync` reads: excluded by `ReadyAt` part 6. A delegate call into the position manager's code (its own `multicall` frames): excluded by `IsPlainCallTo`. A call by an approved account between the check of its standing and the decrease: excluded by `ReadyAt` part 3. Position-manager frames that run with no request (the `subscribe`, `unsubscribe` and `transferFrom` notifications, and `onERC721Received` from `safeTransferFrom`, also for the same position): probed in WSL's review of 2026-12-11, no countercase (reviewed, not executed). A call made inside a use of one of the pool's tokens: `CurrenciesBehave` is then a premise no token theorem delivers (point 6) | the same for the proxy's call; the position manager's call inside it is made by `ALMProxy`'s frame, which is not the manager's |
| Code named by its bytes includes every library it delegate-calls | by the verified source, the position manager's one `DELEGATECALL` is `multicall`, to itself, and the manager has none; not checked on the bytes here | `doCall`, the statement's entry, forwards by `CALL`. The runtime (`almProxyCode`, now in the tree) has one `DELEGATECALL`, at byte 1,281: `doDelegateCall(address,bytes)`, whose selector is in the dispatcher, delegate-calls a target the controller names. The statement asks `doCall` (`AsksAlmProxy` part 3); that `doCall` does not reach the `DELEGATECALL` is for the walk |
| A statement for a holder that is a contract concludes about what the holder's call kept | it concludes about the call itself (`WithdrawnIn` on `CallMade.kept`); that the transaction keeps the call is not asserted | yes, now: `WithdrawnThrough` reads what the proxy's call kept |

**Applied (points 2, 3 and the conduct half of 8): the conduct package.**

5. Integrity's conduct premise `KeptBy` takes repair (b): wherever a call made inside a call of the
   owner's side starts, whoever may act on the position could where that outer call started.
6. `Conduct.lean` holds the one conduct premise, `OwnersSideSendsNothing`, and four lemma statements
   (rows above). The three statements keep their own conduct premises, phrased by outcome, as the
   premises their theorems are proved from.
7. The comments on `SafeSideConduct` and on `LeftAloneThroughout` are corrected.

Three things were left here for the user or the master. The master decided all three on
2026-12-10, and the follow-up below applies them: integrity's signature premise is narrowed to
the one premise's form; integrity's conclusion is extended to the withdrawal's span, so that the
joining lemma is a consequence of it; and the headlines keep their own conduct premises, phrased
by outcome, as the verdict allows ("may stay as the weaker premises the theorems are proved
from").

**Rule 13 checks on the conduct package:**

| Check | `v4_position_kept_headline` (repaired) | the three `v4_conduct_gives_…` lemmas | `v4_kept_gives_left_alone` as first stated. Its premises are now those of `v4_position_kept_throughout` (follow-up below) |
|---|---|---|---|
| Contracts read fresh no later than the reading | yes: `ContractsInPlaceBy` | yes: `ContractsInPlaceBy`, alone or inside `ReadAtBlockEnds` | yes: `ReadAtBlockEnds` |
| A call or execution under a universal quantifier is tied to its block | yes: calls are read from the history's later blocks | yes: later blocks; for the withdrawal's span, `Sends` (admitted next in the block in progress) and `IsRun` | yes: `Sends` and `IsRun` |
| Code named by its bytes | yes: `Lp.RunsPosm` | yes | yes |
| A hash premise for each contract whose mappings are read | yes: `PositionSlotsApart`, `CallersSlotsApart` | yes: the same; over the withdrawal's span, `SpanSlotsApart` | yes: `SpanSlotsApart` |
| Precompile addresses, delegation | n/a | `PermitAccepted` reads the position manager's own call, not the precompile's | as first stated, `NoSignatureAccepted` read a call to address `1`, and a delegation at a precompile address was not excluded. The narrowed premise reads no precompile (follow-up below) |
| The block in progress has its gas limit bound | n/a | yes, where there is one | yes |
| A premise on a call's two ends is not used where the conclusion reads inside | this was the defect; part 3 of `KeptBy` now speaks of every call nested in the call | the one premise is asked of every call, nested or not | `KeptBy` with part 3 |
| Tested on a call deep inside outside code | a member's `safeTransferFrom` to a contract that sends the position back: excluded by part 3 (executed). A member's call inside a hook inside another account's request: covered, since `everywhere` lists it | a request by the owner's side inside a bundle (`multicall`): each bundled call is its own call with the same sender. Inside the manager's callback (`unlockCallback`): the actions run for the account that opened the request, whose own call is covered. Data of a shape the definition does not recognise: counted as naming the position | a call to the position manager inside the subscriber's, a token's or the recipient's code during the withdrawal: in the span (part 3 of `OverWithdrawalSpan`). The withdrawal's own calls to the position manager: not in the span, and `Sends` fixes what they are |
| A discharging theorem concludes the premise's exact form | n/a | each concludes the consumer's premise as written: `KeptBy` over each later block; `LeftAloneThroughout`; `Undisturbed` with the summed fee statement's `moments` and `place` | concludes `LeftAloneBefore` and `LeftAloneInside` as the withdrawal statement writes them; `leftAloneThroughout_iff_overWithdrawalSpan` (proved) shows the span is the same |
| Believed true, and how far that was checked | by reading the 17 entry points of the position manager that write or call out (D14 report) | by reading: each write of the owner, the approved address, an operator word, the subscriber, or the position's liquidity is reached only through a call that names the position, `setApprovalForAll` by the owner, or an accepted permit. Not tried by execution | by reading. Not tried by execution |

**The follow-up of 2026-12-10: the chain from integrity to withdrawal, stated end to end.**

The goal's acceptance condition asks that integrity's conclusion gives the withdrawal statement's
conduct premises by a stated lemma, over exactly the span those premises read, and that the one
conduct premise gives each statement's own. Two gaps were left, and the master decided both.
Nothing in the chain but step c below is proved.

1. **Signatures.** Integrity's signature premise is `NoPermitAccepted`: the position manager
   accepts no permit for this position and no permit-for-all that names an operator for its
   owner. It is the signature part of the one conduct premise, by the same definition
   (`PermitAccepted`, now in `Integrity.lean`). `NoSignatureAccepted`, `AcceptsSignatureBy` and
   `ByPosmCode` are gone. `v4_conduct_gives_kept` now concludes integrity's whole conduct premise,
   `KeptAfter`, as the headline writes it.
2. **Span.** `v4_position_kept_throughout` (`Integrity.lean`, section 6) is integrity's companion
   over the withdrawal's span (`OverWithdrawalSpan`, moved there from `Conduct.lean` with
   `KeptThroughout` and `SpanSlotsApart`). The headline's block-end reading is unchanged.
   `v4_kept_gives_left_alone` now takes the companion's conclusion and nothing else, and it is
   proved.
3. **The headlines keep their own conduct premises**, phrased by outcome. No change.

How the chain now reads, for an owner who sends the withdrawal:

| Step | From | To | By | State |
|---|---|---|---|---|
| a | what the owner's side sends, after the reading (`OwnersSideQuietAfter`) | integrity's conduct premise (`KeptAfter`) | `v4_conduct_gives_kept` | proved (`v4_conduct_gives_kept_proved`) |
| b | integrity's conduct premise over the span (`KeptThroughout`) | integrity's conclusion over the span (`ClosedAndSameThroughout`) | `v4_position_kept_throughout` | stated |
| c | integrity's conclusion over the span | the withdrawal's `LeftAloneBefore` and `LeftAloneInside` | `v4_kept_gives_left_alone` | proved; serves no active headline since 2026-12-11 (the withdrawal statement asks `KeptAsReadThroughout`) |
| d | what the owner's side sends, over the span (`OwnersSideQuietThroughout`) | integrity's `KeptThroughout` over the withdrawal's span, hence the withdrawal's `KeptAsReadThroughout` (`keptAsReadThroughout_of_keptThroughout`) | `v4_conduct_gives_kept_throughout` (replaced `v4_conduct_gives_left_alone`, which concluded `LeftAloneThroughout`, on 2026-12-11) | proved (`v4_conduct_gives_kept_throughout_proved`) |
| d′ | what the owner's side sends, over what outside code did inside a withdrawal call (`OwnersSideSendsNothing`) | the call statement's `KeptAsReadInside` | `v4_conduct_gives_kept_inside` | proved (`v4_conduct_gives_kept_inside_proved`) |
| e | what the owner's side sends, after the reading | the summed fee statement's `Undisturbed` | `v4_conduct_gives_undisturbed` | stated |

Choices made here, for the user to judge:

- **The companion's conclusion has a part that is not new information** (part 4 of
  `ClosedAndSameThroughout`): whoever may act on the position when their call starts leaves it
  the same. It follows from part 3 (such a caller could act at the reading) and the conduct
  premise (a caller that could act at the reading leaves the position the same). It is stated so
  that step c needs the conclusion alone. Without it, step c would also take the conduct premise.
- **The companion is for the owner's withdrawal**, not for any transaction of the block in
  progress. The owner's request changes the position, so the conduct premise cannot be asked of
  the whole transaction. It is asked of what outside code does inside it, and `Sends` fixes the
  rest. So the companion takes the withdrawal statement's own premises about the transaction
  (`ReadAtBlockEnds`, `Sends`, `IsRun`), which is more than it needs: it is believed true for any
  request of that shape.
- **Step c is proved**, though this work was to draft statements only. It is six lines and proves
  no headline. If it should stay a statement, the theorem `v4_kept_gives_left_alone_proved` is
  the one thing to remove.
- **No lemma says that the one premise gives the companion's conduct premise** (`KeptThroughout`
  from `OwnersSideQuietThroughout`). A reader who starts from the one premise reaches the
  withdrawal by step d and does not need it. It would be `v4_conduct_gives_kept` carried to the
  span.

**Rule 13 checks on the follow-up's statements:**

| Check | `v4_position_kept_headline` (signature premise narrowed) | `v4_position_kept_throughout` (new) | `v4_conduct_gives_kept` (restated) | `v4_kept_gives_left_alone` (restated, proved) |
|---|---|---|---|---|
| Contracts read fresh no later than the reading | yes: `ContractsInPlaceBy`, unchanged | yes: `ReadAtBlockEnds`; the position and `read` are the same block's end | yes: `ContractsInPlaceBy` | none of its own: it reads no storage beyond what its premise speaks of |
| A call or execution under a universal quantifier is tied to its block | yes: calls of the history's later blocks | yes: `Sends` (admitted next in the block in progress) and `IsRun`; the calls are those of later blocks, of the block so far and of that run | yes: later blocks | the run is not tied by the lemma. It is an implication between two properties of the same run and holds of any run (proved). The tie is among the companion's premises |
| Code named by its bytes | yes: `PermitAccepted` asks `Lp.RunsPosm` | yes: `Lp.RunsPosm`, `Lp.Ours` | yes | n/a |
| A hash premise for each contract whose mappings are read | yes, unchanged | yes: `SpanSlotsApart`; each account in the conclusion carries its operator word's premise, with what is hashed in the block so far and in the withdrawal | yes, unchanged | n/a: the hash premises are spent in the companion |
| Precompile addresses, delegation | better than before: the premise no longer reads a call to address `1`. It reads the position manager's own call (its data, and that it succeeded) | n/a, the same | n/a | n/a |
| The block in progress has its gas limit bound | n/a | yes | n/a | yes: `landing` is a `BlockInProgress` |
| A premise on a call's two ends is not used where the conclusion reads inside | `PermitAccepted` is about one call, and the premise asks it of every call, nested or not. An accepted permit inside a call that fails later may still be listed; that asks more, never less | `KeptBy` with its part about nested calls, asked over each stretch of the span. The position is concluded to be as read only where the transaction starts, not inside any call. Nothing is assumed of the withdrawal's own call between its two ends: `Sends` fixes its data, and what the position manager's code does with it is for the proof | as in the earlier table | part 4 of its premise speaks of each call's two ends, and so does `LeftAlone`: the same calls, the same two worlds |
| Tested on a call deep inside outside code | a permit inside a bundle (`multicall`): each bundled call runs the position manager's code as a call of its own and is counted. A permit relayed by any contract, from inside a hook, a subscriber or a member's call: counted, whoever sent it. A permit for the position on the signature of an account that owns it only for the length of a member's call: counted, since the first part of `PermitAccepted` does not ask whose signature it was. A permit-for-all for an account that comes to own the position later: not counted here; the member's call that hands the position over lets that account's operators in, and `KeptBy` excludes it | a member's call to the position manager from inside the subscriber's notification, a token's `transfer` or the recipient's code: in the span, and asked `KeptBy`. The same by a stranger: not asked; that it lets nobody in is the statement. A call inside outside code that fails: not listed, and undone. The position manager's own bundled calls (`unsubscribe`, then the removal): not in the span. The subscriber's notification runs between the withdrawal's two checks of the caller's standing: the conclusion says who may act where calls inside it start, and the withdrawal's caller is the owner | as in the earlier table | the calls it speaks of are those of its premise |
| Code named by its bytes includes every library it delegate-calls | by the verified source the position manager's one `DELEGATECALL` is `multicall`, to itself; not checked on the bytes here | the same | the same | n/a |
| A discharging theorem concludes the premise's exact form | the one premise's signature part gives `NoPermitAccepted` as written (`noPermitAccepted_of_ownersSideSendsNothing`, proved) | its conclusion is the premise of `v4_kept_gives_left_alone` as written | concludes `KeptAfter`, part 4 of `v4_position_kept_headline`, by the same definition | concludes `LeftAloneBefore` and `LeftAloneInside` as `v4_withdraws_headline` (deleted 2026-12-12) wrote them; machine-checked |
| A statement for a holder that is a contract concludes about what the holder's call kept | n/a | n/a: the holder sends the transaction | n/a | n/a |
| Believed true, and how far that was checked | by reading. By the verified source, `permit` and `permitForAll` are the only entry points of the position manager that check a signature for a position or an owner; the Permit2 forwarder passes a signature on and writes nothing of the position manager's. `Exec/WitnessIntegrity.lean` evaluates the narrowed premise on its runs (true on all; none exercises a permit). A run in which a permit for another position is accepted was not tried | by reading, as the first form of `v4_kept_gives_left_alone`, whose premises these are. The new parts: the position as read where the transaction starts (as at a block's end: between top-level calls only fees and nonces move), and `SamePosition` in place of `Keeps` (the conduct premise already says it). `Exec/WitnessIntegrity.lean` checks `LeftTheSame` on single transactions: false on the re-entrant trace, where the first draft of the premise held; true on the honest run. The inside of a withdrawal was not run | the `KeptBy` part as before; the signature part is proved; the zero-address part is premise 5 | proved; standard axioms not printed here |

**The zero address before the reading (the user's decision of 2026-12-10, applied 2026-12-11).**

An independent review (Neon, of the integrity interface I0) showed the proof route false as stated:
solmate's `transferFrom` does not ask a token to have an owner, so a call from the zero address,
before the reading, could transfer a token that was never minted into existence, with no record
and no filed pool key; a position read later could then be re-keyed. The user chose to widen the
existing premise rather than read the key at the reading. The changes:

1. `KeptAfter` (part 4 of `v4_position_kept_headline`) takes `posmFreshAt`, and its third part
   asks no call from the zero address in every block after `posmFreshAt`, so also before the
   reading. Its other two parts are unchanged.
2. `v4_position_kept_throughout` asks `NoCallFromZeroThroughout` from `posmFreshAt` (the same
   definition, read from an earlier block).
3. A new hash premise, `PastCallersSlotsApart`: for each account that called the position manager
   in a block after `posmFreshAt` and no later than the reading, the position's words with the
   zero address as owner (`zeroOwnerPre`: the zero address's operator word for that account in
   place of the owner's) are kept apart. Both statements take it.
4. `v4_conduct_gives_kept`, `v4_conduct_gives_left_alone` (replaced on 2026-12-11 by
   `v4_conduct_gives_kept_throughout`) and `v4_conduct_gives_undisturbed` take
   the same widened premises where they restate integrity's.

No other statement text changed. The internal pieces that use these (`KeyFiledStatement`, with
the permit clauses' non-zero owner) are in `Proof/IntegrityInterface.lean`.

**Rule 13 checks on the widening:**

| Check | `v4_position_kept_headline`, `v4_position_kept_throughout` (widened) | the three `v4_conduct_gives_…` (widened) |
|---|---|---|
| Contracts read fresh no later than the reading | yes, unchanged; the widened premises reach back exactly to the position manager's fresh block | the same |
| A call or execution under a universal quantifier is tied to its block | yes: the calls of the blocks after `posmFreshAt` (and, for `PastCallersSlotsApart`, no later than `readAt`), of the block so far and of the withdrawal's run | the same |
| Code named by its bytes | yes: both premises read only calls with `Lp.RunsPosm` | the same |
| A hash premise for each contract whose mappings are read | yes: the position manager's mapping `isApprovedForAll` is now also read at the zero address, for each earlier caller, and `PastCallersSlotsApart` is that word's premise. It ranges over the callers that did call, a finite list, not over all addresses (a premise over all addresses would be false) | the same |
| Precompile addresses, delegation | n/a | n/a |
| The block in progress has its gas limit bound | the companion: unchanged | unchanged |
| A premise on a call's two ends is not used where the conclusion reads inside | n/a: both new premises are about every call, nested or not | the same |
| Tested on a call deep inside outside code | a call from the zero address nested anywhere, before or after the reading: excluded. An operator of the zero address calling before the reading: its operator word is watched, and the permit clauses refuse a zero owner | the same |
| Code named by its bytes includes every library it delegate-calls | unchanged | unchanged |
| A discharging theorem concludes the premise's exact form | `v4_conduct_gives_kept` concludes the widened `KeptAfter` as the headline writes it | the same |
| A statement for a holder that is a contract concludes about what the holder's call kept | n/a | n/a |
| Believed true, and how far that was checked | by reading: nobody holds a key for the zero address, so no transaction comes from it, and no code runs there; the two premises are as certain as before. That they suffice for the proof's past induction (C4) is by reading the I0 review's finding 3; C4 is not proved | the same |

**Applied (points 4, 6, 7 and the corollary of 8):**

8. `v4_removes_as_asked_headline` (`IntegrityRemovals.lean`) and `v4_withdrawal_pays_headline`
   (`WithdrawalPays.lean`) are drafted. Both are new headlines and wait for the user's approval.
9. Both token theorems are for a call not made inside a use of the token (`TriedOutside`, which is
   `TriedInNext` with `NoFrameInProgress` for the token).
10. `UsdcRead` fixes the bytes of `SignatureChecker` at
    `0x800C32EaA2a6c93cF4CB51794450ED77fBfbB172`. `KeepsUsdcInOrder` and `UsdcAdminQuiet` are gone;
    `UsdcAdminSilent` asks that the proxy's admin has no code at the end of block `freshAt` and the
    same nonce where the call starts.

One reading of the decision is for the user or the master to confirm: the decision replaces "the
premise on the configuration". `KeepsUsdcInOrder` also asked that USDC is not paused, that neither
the manager nor the recipient is blacklisted, and that the supply stays below `2^127`. That half
is kept, as `UsdcKeptUsable`, still in the form of a call's two ends. Dropping it would make
`usdc_behaves` false; restating it by what each role sends is not done.

**Rule 13 checks on these four:**

| Check | `weth_behaves`, `usdc_behaves` (repaired) | `v4_removes_as_asked_headline` | `v4_withdrawal_pays_headline` |
|---|---|---|---|
| Contracts read fresh no later than the reading | the token's code is read at the end of block `freshAt`, with what is taken from its creation; for USDC `freshAt ≤ readAt` | yes: `ContractsInPlaceBy` | yes: `ReadAtBlockEnds` |
| A call or execution under a universal quantifier is tied to its block | yes: `TriedOutside` contains `TriedInNext` | yes: a call among what a later block did | yes: `Sends` and `IsRun` |
| Code named by its bytes, with every library it delegate-calls | WETH: one code. USDC: the proxy, the implementation and now the library. The library's hash was not read from the chain here | `Lp.RunsPosm` | `Lp.RunsPosm` |
| A hash premise for each contract whose mappings are read | yes: `WethSlotsApart`, `UsdcSlotsApart` | yes: `PositionSlotsApart` | `SpanSlotsApart`, and the fee statement's `NoSlotCollision` over the history; whether the block in progress needs its own form is open |
| Precompile addresses, delegation | USDC's admin: no code at the reading and an unchanged nonce, so no delegation | n/a | as in the withdrawal statement (`PlainRecipient`) |
| The block in progress has its gas limit bound | yes | n/a | yes |
| A premise on a call's two ends is not used where the conclusion reads inside | the wiring premise that did this is gone. `UsdcKeptUsable` still speaks of two ends; with the code fixed, no call pauses and unpauses | n/a | the one conduct premise is asked of every call |
| Tested on a call deep inside outside code | the proxy's delegate call into the implementation, and a call made by a token's own code: excluded by `TriedOutside`. A call to the token inside `c`: it opens its own use | a decrease carried by one call of a bundle, or by `modifyLiquiditiesWithoutUnlock` from inside a session: covered, as for additions. A hook that calls the manager during the decrease: its calls are not the position manager's and are not counted | a subscriber that trades when it is told: its swaps are moments before the removal (`momentsThrough`) |
| A discharging theorem concludes the premise's exact form | each concludes `TokenBehaves` for the call; the withdrawal statements ask it of `ownCall execution` and of calls made by other code, none inside a use of the token | n/a | concludes the withdrawal statement's `Withdrawn` |
| A statement for a holder that is a contract concludes about what the holder's call kept | n/a | it reads calls a block kept | it is for a transaction sent by the owner |
| Believed true, and how far that was checked | by reading. Not tried by execution; neither token's code is in the tree | by reading the decrease path of the position manager (`_decrease`, `validateMinOut`) against the additions statement. Not tried by execution | by reading. The fee statements it leans on are proved for completed blocks only |

None of the countercases behind these changes was tried by execution here, other than integrity's. Rule 14 asks that each
is, before proof work rests on the repaired text.

## Two defects found and fixed in `v4_withdraws_headline` (2026-12-10)

The statement was deleted on 2026-12-12 (the pays form replaced it); `v4_withdrawal_pays_headline`
shares the premises these fixes repaired.

1. **It was false for a token that refuses the payment.** What the statement asks of outside code
   inside the transaction was asked of what was kept (`executionDid`, then `rootDid`), which lists
   what a call's code did only when the call succeeded. For a token that reverts on the manager's
   `transfer` the withdrawal fails and nothing is listed, so every premise about the transaction
   held with nothing to be about while `Withdrawn` was false. Fixed: those premises read what the
   transaction tried (`attempt`, built on `tried` in `Blanc/Chain/HistoryFrames.lean`), kept or
   not. The token's rules inside the transaction are asked call by call (`KeepsRulesInside`),
   because a transaction that fails is undone as a whole. The conclusion still reads what was
   kept. The safety statements keep the kept-only record.
2. **A caller at the zero address was not covered.** Fixed: `NoCallFromZeroThroughout` is a
   premise (virtually certain), over the blocks after the reading, the block so far, and what the
   withdrawal tried. The integrity statement carries the same premise over later blocks.

"Not rebuilt since the move" means the proof file was moved here from `Review/` with only its
imports rewritten, and has not been elaborated on this branch since. Its imports resolve.

## The Jaune this branch builds against

The branch pins Jaune at `127729c` on Jaune's branch `claude/blanc-uniswap-line-v1` (worktree
`~/jaune/.worktrees/v4-jaune-surgery`), which is Blanc `main`'s pin `eadc6fc` plus this goal's changes to
Jaune. A change to Jaune is made there, pushed, and the pin here moved in the same sitting. So far:

- `62f4c6f`: the field `message` of `Transaction.Result` and `SystemCall.Result` is `messageResult`.
- `f4b77fa`: `Frame.TopResult` is gone. `Frame.runTop` returns the settled `Frame.Result`, and
  `TopLevel.Result.frame` holds it directly. The machine a top-level frame enters with is no longer
  stored; `Frame.topLevelExecution?` computes the code root from the frame. Blanc's `Lp.topRoot` is
  replaced by it.
- `9b02094`: `Body.Prefix`, what a block body has produced after some of its operations, is
  `Body.InterimResult`; `Block.Commitments.ofPrefix` is `Block.Commitments.ofInterimResult`; the modules
  `Jaune.Run.Prefix` and `Jaune.Run.PrefixFacts` are `Jaune.Run.InterimResult` and
  `Jaune.Run.InterimResultFacts`. A rename only; every use in Blanc is renamed with it.
- `b81bc70`: `Body.runRecorded` returns the structure `Body.RecordedResult` (the per-operation
  records and the interim result at the end) in place of a bare pair. `Body.Phase`, `Body.Phase.Ran`,
  `PreRoots` and `RequestRoots` are gone; `BlockInProgress` in `Withdrawal.lean` states its two runs as
  `Body.runRecorded … = .ok …` directly.
- `4052e0c`: `Root` has three fields: the frame, the machine at the first instruction of the called
  code, and the equation saying that entering the frame from its checkpoint gives that machine. A
  `Root` can no longer pair a frame with an unrelated run. `Root.outcome` and `Root.run` are computed
  from the machine. `Root.ofEntry` takes the equation. Blanc's unused `Lp.root`, which built a root
  from a nested call's entry, is deleted.
- `127729c`: `Root` is `TopLevel.Execution`: one top-level message call that ran code. With it,
  `Frame.enteredRoot` is `Frame.topLevelExecution?`, the `enteredRoot` of a top-level result and of an
  operation result is `execution?`, every `roots` is `executions`, and the module
  `Jaune.FrameRun.EnteredRoots` is `Jaune.FrameRun.EnteredExecutions`. A rename only; the entries above
  are written with the new names. Of Blanc's own names that say "root" for the same thing,
  `rootDid` is now `executionDid` and the unused `rootTried` is gone; `rootPoints`, `RootCodeAt`
  and binders named `root` in files the statements do not read are not renamed.

Blanc records its Jaune pin in four more places that a gate checks at landing
(`python3 scripts/report-pin-readers.py` lists them). They still name `eadc6fc` and are brought up
once, when the branch lands.

## Proof files that do not elaborate

None. On 2026-12-10 one build on WSL, against Jaune `127729c`, covered every Lean module of the
library, `Blanc.lean` and the 723 files under `Blanc/`, and every one built:

- the root `Blanc`, whose imports reach 653 modules, the earlier proofs over the point list among
  them;
- the 43 modules under `Headline/` (13), `Exec/` (7) and `Proof/` (23) that the root does not reach;
- 19 modules outside those three directories that the root does not reach and that the 43 import;
- 8 modules that nothing above imports: `BeforeSwapAllocatorWrite`, `BeforeSwapEncoderCall`,
  `BeforeSwapEncoderReturn`, `BytesEncoderReturn`, `HookCallOrigin`, `PacketAllocatorWalk` and
  `PacketFinalizerWalk` under `Blanc/Lift/UniswapV4/PoolManager/`, and
  `Blanc/Uniswap/V4/RuleBookWitness.lean`.

What it took. The Jaune change `f4b77fa` broke 14 files under `Blanc/Chain/` and five under
`Proof/`; they were repaired on 2026-12-10 (`ScanFramesFacts` and `StaticSubtree` on the Mac). The
seven targets of that repair were `Proof/SolvencyEtherProof`, `Proof/SolvencyTokenProof`,
`Proof/SolvencyByRulesCallProof`, `Proof/FeesOwedProof`, `Proof/FeeAccrualProof`,
`Proof/EtherNextRoot` and `Proof/OuterReturnLockRoot`. The proof files written against the
definitions this revision changed were ported:

- `Proof/FeeAccrualCallBooks.lean` reads `callCredits` and `readsPoolIn`;
- for the fees-owed proof, the port to `readsPoolIn` is in `Proof/FeesOwedMoments.lean`, and
  `Proof/FeesOwedProof.lean` reads `callCredits`, `usedTicksWord`, `liquidityUsing` and `heldAt`;
- `Proof/FeesOwedMoments.lean` and `Proof/FeesOwedHelpers.lean` name `Blanc.V4.selModifyLiquidity`,
  which `Proof/F2Integrity.lean` now uses in place of its copy;
- `Proof/SolvencyByRulesCallProof.lean` reads the restructured rules (`IsManagerCall` as
  `SentByManagerCode` and `IsOfKind`, `RulesOver` over `movesOver`).

No other module needed a change for the new pin. Ten lemmas that the proofs had copied word for
word are now kept once: in `Proof/SolvencyShared.lean`, `Blanc/Chain/EtherEnterFacts.lean`,
`Blanc/Chain/EtherHistoryFrames.lean` and `Proof/FeeAccrualCallBooks.lean`.

Those repairs read a frame that enters no code through the lemma `runTop_done_of_no_execution`. It
is in `Blanc/Chain/TopLevelFacts.lean`, a module no statement imports, beside
`topRun_frame_sources` and `topSettlement_state`. It is a candidate for Jaune.

Each native theorem in the table reaches only `propext`, `Classical.choice` and `Quot.sound`.
`Proof/HeadlineAxioms.lean` holds one row for each of the six (`#expect_axioms`, Jaune's
from-scratch walk) and fails to build if one reaches anything else.

`Exec/WitnessFees.lean` runs the two fee statements' definitions on the executed witness; it builds
under the present pin. It does not run `v4_fees_accrue_undisturbed`.

`SurfaceCheck.lean` defines the machine check of what a statement reaches. Each statement's file
asserts that its surface is clean. `SolvencyChecks.lean` and `SurfaceChecks.lean` pin, for every
statement, which of Jaune's names for the record of a run it reaches.

Not registered in `Blanc.lean`: the root names 545 of the 723 modules. Of the 178 it does not name,
it reaches 108 through the ones it names (`Blanc/Uniswap/V4/LiquidityCall.lean` and
`Blanc/Chain/TopLevelFacts.lean` among them) and does not reach 70: the 43, 19 and 8 counted above,
with every module under `Headline/` and the proofs of the table among the 43. The root is generated
(`scripts/generate-root.py`) and is brought up once, when the branch lands.

Still in the vocabulary files, and no longer current: the earlier statements over the point list
(`v4_solvent`, `v4_solvent_ether`, `v4_ledger_token`, `v4_ledger_ether`, `v4_fees_accrue`,
`v4_rule_book_execution`, `v4_solvent_by_rules`). They were rescinded on 2026-12-04. They are
still pinned by `scripts/statement-freeze/uniswap-v4/` and used by files under `Proof/`, `Exec/`
and `Instance.lean`, so removing them is a separate step.

### Calls inside a withdrawal

[`CallTriedInside.lean`](../Proof/CallTriedInside.lean) locates a nested attempt
with `TriedInNext.inside`. The lemma `tried_direct` carries the active-frame
exclusion into a direct child. The lemma `CallMade.kept_child` places a
successful child's kept subtree in the parent's kept trace.

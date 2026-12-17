# USDC in the deployed-bytecode claim map

## 5.3 USDC

### When does USDC meet the payment conditions?

`Blanc.V4.Headline.usdc_behaves_proved` (`Blanc/Composition/Uniswap/V4/Usdc/Behaves.lean:27`) proves `Blanc.V4.Headline.usdc_behaves` (`Blanc/Composition/Uniswap/V4/Headline/TokenTheorems.lean:741`) for the deployed **proxy,
V2.2 implementation and SignatureChecker library**. The selected call may
have any caller, provided no USDC frame is in progress when it starts. It
must be a call tried in the next admitted transaction on the specified
history and block prefix.

The conclusion supplies the token conditions for [withdrawal](uniswap-v4-position-manager.md).
It covers the manager's balance and allowance rules, the balance bound
below 2¹²⁷ at attempted removals and the response to funded transfer
requests. Outside calls are accounted for from entry to return. A failed
outside call restores its starting balances. Removal limits and payment
conditions still use the **attempt**, including actions that may be undone.

The history uses the manager forks and a fresh manager reading. At that block
end the three runtimes, proxy wiring and version must match. At the later or
equal reading the token must be unpaused, neither manager nor recipient
blacklisted, and supply below 2¹²⁷ base units. The manager must start with no
allowances and balances must be covered by supply. The hash assumptions
include the history, the landing prefix and the whole transaction attempt.

`Blanc.V4.Headline.usdc_sends_keep_usable_proved` (`Blanc/Composition/Uniswap/V4/Usdc/Behaves.lean:18`) proves `Blanc.V4.Headline.usdc_sends_keep_usable` (`Blanc/Composition/Uniswap/V4/Headline/TokenTheorems.lean:650`).
With the deployed-code readings, outside call, separated slots and admin
silence, restrictions on the other roles suffice to preserve usability.
The pauser must refrain from pausing, the blacklister from targeting
PoolManager or the recipient, and minters from requests that take supply
to or above the bound. These conditions cover intervening blocks, the
landing prefix and the attempt.

The recipient must differ from PoolManager and address zero. At least one
call level must be available for the proxy. The following sufficient budgets
apply per transfer through the proxy.

| Recipient condition | Gas |
|---|---:|
| Any qualifying recipient | 41,604 |
| Nonzero recipient word at every payment start | 24,232 |

### Where do the initial balances and allowances come from?

`Blanc.V4.Usdc.Books.CreationReadings.manager_books` (`Blanc/Composition/Uniswap/V4/Usdc/CreationReadings.lean:60`) derives the two initial accounting facts
and the fork condition for the history starting at PoolManager deployment.
It uses a numbered mainnet history from a seed reading at block 6,307,509
through block 21,688,329. The seed lists **every nonzero USDC storage word**
at that earlier boundary. The argument tracks four implementation versions
through three changes of administration and implementation.
`Blanc.V4.Usdc.UpgraderConduct.readings` (`Blanc/Composition/Uniswap/V4/Usdc/UpgraderLifted.lean:34`) connects the recorded code and state
conditions to the three deployed upgraders.

| New implementation | Code and upgrader state read at end of | Window opens | Window closes |
|---|---:|---:|---:|
| V2 | 10,743,405 | 10,743,406 | 10,743,414 |
| V2.1 | 12,317,805 | 12,317,806 | 12,317,814 |
| V2.2 | 18,963,709 | 18,963,710 | 18,963,716 |

The argument requires readings **before** each window opens, plus the
admin and implementation slots at both edges, the signed opening calls,
the admin's account and nonces, separation for the relevant reads and
writes, and conditions on creation and traffic. Observing code later in
a window cannot supply the earlier reading.

The history must exclude USDC recovery of the manager address from the
block after the seed through the deployment block inclusive. This covers
failed paths too. Once installed, the manager cannot authorize a USDC
signature in the covered frames by `Blanc.V4.Usdc.Books.manager_cannot_sign` (`Blanc/Composition/Uniswap/V4/Usdc/ManagerSignature.lean:47`).
`Blanc.V4.Usdc.Books.CreationObservations.solvent` (`Blanc/Composition/Uniswap/V4/Usdc/SignedSolvency.lean:44`) applies the [solvency result](uniswap-v4-pool-manager.md)
to USDC at a later locked observation. It requires the historical conditions,
the recovery exclusion, admin nonce three at the tip, the fresh manager and
USDC readings, and the applicable storage separation. It does not require
a proposed withdrawal.

## Artifacts

The first three rows supply the deployed code for the call results.
The remaining six identify historical implementations and upgraders used
to establish the initial books. The lift certificates record runtime
observations. Their creation fields below make no claim about when the
implementations became active.

| Contract | Address | Runtime bytes | Keccak-256 codehash | Creation transaction | Block |
|---|---|---|---|---|---|
| FiatTokenProxy | 0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48 | 2,186 | 0xd80d4b7c890cb9d6a4893e6b52bc34b56b25335cb13716e0d1d31383e6b41505 | not recorded | — |
| FiatToken V2.2 | 0x43506849d7c04f9138d1a2050bbf3a0c054402dd | 23,464 | 0xcdfb7d322961af3acae7a8f7ee8b69c205b36f576cc5b077f170c7eb8ecbe3ea | not recorded | — |
| SignatureChecker | 0x800c32eaa2a6c93cf4cb51794450ed77fbfbb172 | 1,741 | 0x76cfc2ce63b1f05cb58ae553090665c2aabf2e13cf8a0e6da755c096fc5295dd | not recorded | — |
| FiatToken V1 | 0x0882477e7895bdc5cea7cb1552ed914ab157fe56 | 12,123 | 0x767fcf585fbd2983505154555f183b121c91e5dd4d56608f2d6448fb82a1fdfa | not recorded | — |
| FiatToken V2 | 0xb7277a6e95992041568d9391d09d0122023778a2 | 23,145 | 0x6585b3e681cfbce2d13afdb0454af969e56e1bcc874f5445defd939a81d578d3 | not recorded | — |
| FiatToken V2.1 | 0xa2327a938febf5fec13bacfb16ae10ecbc4cbdcf | 21,483 | 0x10d68f9bb2ba9f5e9163cadc4a3446be0c6b2ab8b1b65079e79dcd94a6dc329c | not recorded | — |
| V2 upgrader | 0xed24bd79a3f2ba4325e9c553164e299c65e272fc | 9,524 | 0xd66ab0f3d2165b9b0aa3828f826a7de7211dc491a269f86ca86bb2423697ed1d | not recorded | — |
| V2.1 upgrader | 0xd13689e8da0ed95b55100e27b7dbc95c03b5259b | 9,415 | 0x4d3fbeb90a3aaa7df2decaaf1d9a9ebb60a589b429850c44a3dcd6e47a4860ff | not recorded | — |
| V2.2 upgrader | 0x9999fa87f5a1d1c64e7c709838b92006ab0cc1ad | 11,834 | 0xc6eec3747174afe4365b60285a583136eed81a4fa9087f003851676b6822981f | not recorded | — |

### System calls

The withdrawal application also reads two system runtimes at the history
tip. Given those readings, `Blanc.V4.Headline.systemCodesQuiet_of_codes` (`Blanc/Composition/Uniswap/V4/Application/SystemCode.lean:52`) establishes that the
pre-execution code is nonempty, is free of call and creation opcodes, and
does not designate a delegate. This is a condition on execution before
the transactions. It proves no retention property for either system contract.

| System contract | Address | Bytes | SHA-256 | Definition |
|---|---|---:|---|---|
| EIP-4788 beacon roots | 0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02 | 97 | cb7bd3e115730f7d57c15cd892880ed517ff4421bf43dfc7591198868fffe31d | `Blanc.V4.Headline.beaconRootsCode` (`Blanc/Composition/Uniswap/V4/Application/SystemCode.lean:19`) |
| EIP-2935 history storage | 0x0000F90827F1C53a10cb7A02335B175320002935 | 83 | 41cd74981e0201f79ebca054c4e8102a7e6faa28ce015d0048ab2250c1222c67 | `Blanc.V4.Headline.historyStorageCode` (`Blanc/Composition/Uniswap/V4/Application/SystemCode.lean:29`) |

## Summary matrix

| Result | Scope | Required facts |
|---|---|---|
| Usability | After a reading and during an outside attempt | Code, wiring, version, usable balances and supply, role restrictions and slot separation |
| Token behavior | Call tried outside USDC | Usability conditions plus fresh manager, initial accounting facts, payment depth and gas |
| Initial books | Seed through manager deployment | Numbered history, code and storage readings, upgrade traffic, signature and separation conditions |
| Solvency | Later locked observation | History, readings, separation and unchanged admin nonce at the tip |

## Disclosures and limits

This argument does not cover a call made inside an active USDC frame.
It assumes the stated conduct of privileged accounts. It gives no guarantee
against a future upgrade, pause or blacklist. No conclusion about WETH
follows. The initial books use the seed and upgrade history. No alternative
proof from a whole-storage snapshot at manager deployment is claimed.
The required history includes execution observations that a collection
of account proofs alone cannot establish.

## Named premises and definitions

| Name | Declaration | Role |
|---|---|---|
| `TriedOutside` | `Blanc.V4.Headline.TriedOutside` (`Blanc/Composition/Uniswap/V4/Headline/TokenTheorems.lean:172`) | Tried in the next admitted transaction with no active frame of the specified token. |
| `UsdcRead` | `Blanc.V4.Headline.UsdcRead` (`Blanc/Composition/Uniswap/V4/Headline/TokenTheorems.lean:439`) | Code, implementation and admin slots, initialization and availability at the specified block ends. |
| `UsdcUsableAt` | `Blanc.V4.Headline.UsdcUsableAt` (`Blanc/Composition/Uniswap/V4/Headline/TokenTheorems.lean:403`) | The token is open to both parties and the supply is below the bound. |
| `UsdcAdminSilent` | `Blanc.V4.Headline.UsdcAdminSilent` (`Blanc/Composition/Uniswap/V4/Headline/TokenTheorems.lean:423`) | A plain admin at the fresh block and an unchanged nonce at call entry. |
| `UsdcRolesSilent` | `Blanc.V4.Headline.UsdcRolesSilent` (`Blanc/Composition/Uniswap/V4/Headline/TokenTheorems.lean:602`) | Restrictions on pause, blacklist and mint requests across the relevant span. |
| `UsdcSlotsApart` | `Blanc.V4.Headline.UsdcSlotsApart` (`Blanc/Composition/Uniswap/V4/Headline/TokenTheorems.lean:622`) | Separation covers balances, allowances, proxy slots and execution hashes. |
| `UsdcPaymentChosen` | `Blanc.V4.Headline.UsdcPaymentChosen` (`Blanc/Composition/Uniswap/V4/Headline/TokenTheorems.lean:695`) | Recipient, depth and either transfer budget. |
| `RecipientHoldsAtPayment` | `Blanc.V4.Headline.RecipientHoldsAtPayment` (`Blanc/Composition/Uniswap/V4/Headline/TokenTheorems.lean:679`) | Tests the recipient word at each transfer start. |
| `TokenBehaves` | `Blanc.V4.Headline.TokenBehaves` (`Blanc/Composition/Uniswap/V4/Headline/Withdrawal.lean:912`) | The token-specific part of the withdrawal conditions. |
| `UsdcFromCreation` | `Blanc.V4.Headline.UsdcFromCreation` (`Blanc/Composition/Uniswap/V4/Headline/TokenTheorems.lean:451`) | No manager allowances and supply covering the balances at the fresh block. |
| `UsdcSeedAt` | `Blanc.V4.Usdc.UsdcSeedAt` (`Blanc/Composition/Uniswap/V4/Usdc/Seed.lean:156`) | Complete nonzero storage and exact listed words at the seed. |
| `usdcWindows` | `Blanc.V4.Usdc.ProxyWindows.usdcWindows` (`Blanc/Composition/Uniswap/V4/Usdc/ProxyWindows.lean:73`) | Three upgrade intervals and their implementing contracts. |
| `CreationObservations` | `Blanc.V4.Usdc.Books.CreationObservations` (`Blanc/Composition/Uniswap/V4/Usdc/CreationReadings.lean:15`) | Numbered history with the stated code, account, slot, caller and frame observations. |
| `NoManagerRecovery` | `Blanc.V4.Usdc.Books.NoManagerRecovery` (`Blanc/Composition/Uniswap/V4/Usdc/CreationBooks.lean:20`) | No recovery returning the manager address from a USDC context in the specified interval. |
| `CreationReadings` | `Blanc.V4.Usdc.Books.CreationReadings` (`Blanc/Composition/Uniswap/V4/Usdc/CreationReadings.lean:57`) | Creation observations together with the signature exclusion. |
| `CreationTraffic` | `Blanc.V4.Usdc.Books.CreationTraffic` (`Blanc/Composition/Uniswap/V4/Usdc/ManagerHistory.lean:31`) | Caller and code tests on deployment-block frames, including reverted frames. |
| `OnFrames` | `Blanc.V4.Usdc.Books.OnFrames` (`Blanc/Composition/Uniswap/V4/Usdc/BookHistory.lean:13`) | Ranges over implementation frame entries after the seed through deployment. |
| `usdcTransferGasFresh` | `Blanc.V4.Headline.usdcTransferGasFresh` (`Blanc/Composition/Uniswap/V4/Headline/TokenTheorems.lean:670`) | Sufficient transfer allowance under the general recipient condition. |
| `usdcTransferGasHeld` | `Blanc.V4.Headline.usdcTransferGasHeld` (`Blanc/Composition/Uniswap/V4/Headline/TokenTheorems.lean:675`) | Lower sufficient allowance when the recipient word is nonzero at each payment start. |

## Uses of the shared API

`Blanc.Chain.fromBlock` (`Blanc/Chain/HistoryFromBlock.lean:31`) retains the manager deployment block and the later runs
of that same history. The call proofs use the deployed runtime lifts
`Blanc.Lift.Usdc.Proxy.lift` (`Blanc/Lift/Usdc/Proxy/Lift.lean:20`), `Blanc.Lift.Usdc.Impl.lift` (`Blanc/Lift/Usdc/Impl/Lift.lean:20`) and `Blanc.Lift.Usdc.Lib.lift` (`Blanc/Lift/Usdc/Lib/Lift.lean:20`).
Each applies `Blanc.Lift.lift_sound_located_checked` (`Blanc/Lift/Sound.lean:1561`) to a frame entering at program
counter zero and ending in a stop or revert.

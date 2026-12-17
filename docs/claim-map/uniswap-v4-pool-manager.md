# PoolManager in the deployed-bytecode claim map

## 5.1 PoolManager

At a **locked** observation, the manager has enough of the currency to cover
its obligations to any specified finite sets of holders and positions. Those
obligations combine the selected ERC-6909 balances, stored protocol fees and
amounts owed to the selected positions. A covered observation is a block end
or the start of a successful, retained call that ran code. The result concerns
one currency at a time.

The manager history uses Cancun, Prague, Osaka, BPO1 and BPO2. It starts the
accounting argument from a block end with the deployed runtime and zero
storage except possibly the owner word. The observation is in a later block.
The storage addresses derived from actual hashes, constants and the listed
reads must be sufficiently far apart.

### What covers the obligations?

| Currency | Statement and proof | Condition specific to the currency |
|---|---|---|
| Native ether | `Blanc.V4.Headline.v4_solvent_ether_headline` (`Blanc/Uniswap/V4/Headline/Solvency.lean:318`) proved by `Blanc.V4.Headline.v4_solvent_ether_headline_native` (`Blanc/Uniswap/V4/Proof/SolvencyEtherProof.lean:1287`) | The parent state's total ether plus the block's withdrawals stays below 2²⁵⁶ for every block after the fresh reading. |
| Token | `Blanc.V4.Headline.v4_solvent_given_honesty` (`Blanc/Uniswap/V4/Headline/Solvency.lean:280`) proved by `Blanc.V4.Headline.v4_solvent_given_honesty_native` (`Blanc/Uniswap/V4/Proof/SolvencyTokenProof.lean:1535`) | The token respects limits on decreases of the manager's balance and answers its balance queries truthfully through the observation block. |
| Token with explicit rules | `Blanc.V4.Headline.v4_solvent_by_rules_headline` (`Blanc/Uniswap/V4/Headline/SolvencyByRules.lean:316`) proved by `Blanc.V4.Headline.v4_solvent_by_rules_headline_native` (`Blanc/Uniswap/V4/Proof/SolvencyByRulesCallProof.lean:1265`) | Begin with no manager allowance. The subsequent six rules constrain debits, allowance growth, transfers, other calls and decoded balance answers. They must hold through the observation block. |

### How much fee growth belongs to a position?

`Blanc.V4.Headline.v4_fees_owed_headline` (`Blanc/Uniswap/V4/Headline/FeesOwed.lean:320`) and its proof
`Blanc.V4.Headline.v4_fees_owed_headline_native` (`Blanc/Uniswap/V4/Proof/FeesOwedProof.lean:865`) reconstruct liquidity from retained operations.
At a liquidity call for the position, the reported fee for a side is the
growth accrued inside the range times the liquidity then held, divided by
2¹²⁸ and rounded down. The one-step growth equation applies when the next
moment has positive liquidity. The order used here is the order of effects,
so the pool reading can occur after an external callback.

`Blanc.V4.Headline.v4_fees_accrue_undisturbed` (`Blanc/Uniswap/V4/Headline/FeesOwed.lean:429`) and
`Blanc.V4.Headline.v4_fees_accrue_undisturbed_native` (`Blanc/Uniswap/V4/Proof/FeesAccrueUndisturbedClosed.lean:10`) connect a positive-liquidity reading at
block end to a later moment. If no liquidity call on that position takes
effect in the intervening interval, liquidity stays fixed and the intervening
credits add to the growth at the reading. Growth uses **256-bit word
arithmetic**. The later withdrawal theorem in [PositionManager](uniswap-v4-position-manager.md)
uses this distinction between growth and the rounded fees.

### Constructor and runtime

`Blanc.V4.managerCode_eq_returned` (`Blanc/Uniswap/V4/CreationCodeEq.lean:27`) identifies the constructor's returned bytes.
`Blanc.V4.creation_roots_manager` (`Blanc/Uniswap/V4/Creation.lean:219`) proves `Blanc.V4.CreationRootsManager` (`Blanc/Uniswap/V4/Creation.lean:73`) for a creation at the
manager address that executes the specified code, commits and survives
rollback. It also needs the enclosing-frame, pending-deletion and empty
transient-storage conditions. This result is about the return boundary.
A fresh block-end reading remains a separate premise.

## Artifacts

The creation transaction in `scripts/lift/certificates.json` has index 175.
Its 24,226-byte creation input comprises a 185-byte constructor, the runtime
template and a 32-byte owner word. The constructor writes the manager address
at runtime offset 13,606 in the template's zeroed 32-byte window. The table
hashes the **installed runtime**. The block in the final column records
creation, independently of the later runtime observation.

| Contract | Address | Runtime bytes | Keccak-256 codehash | Creation transaction | Block |
|---|---|---|---|---|---|
| PoolManager | 0x000000000004444c5dc75cb358380d2e3de08a90 | 24,009 | 0x785f1014552b7ce7d5fb7d0c970ca60edee94fd00425d7ca21609acac7ce1293 | 0x747e0e02b7590eed32cface28e83260884e0b80675f5ae223c6888053aa68528 | 21,688,329 |

## Summary matrix

| Result | Scope | Required facts |
|---|---|---|
| Solvency | Locked observation | Fresh manager, separated slots and either ether bounds or token behavior |
| Fees | Moments on one pool and side | Fresh manager and separated reads, plus positive liquidity and no effective liquidity call on the position for the interval result |
| Creation | Kept return boundary | Specified creation frame and creator environment |

## Disclosures and limits

There is no solvency claim at an arbitrary unlocked point. Balance coverage
alone gives no withdrawal guarantee. In particular, a generic token rule
book requires evidence about the token. See [USDC](uniswap-v4-usdc.md) for
one concrete instance. The constructor theorem does not establish historical
inclusion or exclude later activity in the deployment block. The hash
premises concern the listed and executed inputs. They assert no global
collision resistance.

## Named premises and definitions

| Name | Declaration | Role |
|---|---|---|
| `managerForks` | `Blanc.V4.managerForks` (`Blanc/Uniswap/V4/History.lean:34`) | Forks for the manager history. |
| `FreshAtBlockEnd` | `Blanc.V4.Headline.FreshAtBlockEnd` (`Blanc/Uniswap/V4/Headline/Solvency.lean:113`) | The manager has its runtime and only the owner slot may be nonzero. |
| `ObservedIn` | `Blanc.V4.Headline.ObservedIn` (`Blanc/Uniswap/V4/Headline/Solvency.lean:80`) | The two observation points available in the selected block. |
| `Locked` | `Blanc.V4.Locked` (`Blanc/Uniswap/V4/Layout.lean:313`) | No open manager session at the observation. |
| `obligations` | `Blanc.V4.obligations` (`Blanc/Uniswap/V4/Ledger.lean:106`) | Claim-token balances, protocol fees and amounts owed to positions. |
| `NoSlotCollision` | `Blanc.V4.Headline.NoSlotCollision` (`Blanc/Uniswap/V4/Headline/Solvency.lean:230`) | Separation for this history and these reads. |
| `EtherFitsFrom` | `Blanc.V4.Headline.EtherFitsFrom` (`Blanc/Uniswap/V4/Headline/Solvency.lean:247`) | The blockwise ether bound, starting after the fresh block. |
| `TokenHonest` | `Blanc.V4.Headline.TokenHonest` (`Blanc/Uniswap/V4/Headline/Solvency.lean:184`) | Balance and query restrictions over the indicated block interval. |
| `ObeysRules` | `Blanc.V4.Headline.ObeysRules` (`Blanc/Uniswap/V4/Headline/SolvencyByRules.lean:283`) | Initial allowances and the subsequent block rules. |
| `ManagerHashesApart` | `Blanc.V4.Headline.ManagerHashesApart` (`Blanc/Uniswap/V4/Headline/Solvency.lean:226`) | Spacing of manager hashes, listed reads and constant preimages. |
| `Undisturbed` | `Blanc.V4.Headline.Undisturbed` (`Blanc/Uniswap/V4/Headline/FeesOwed.lean:390`) | No effective liquidity call on the specified position in the interval. |
| `creditedFrom` | `Blanc.V4.Headline.creditedFrom` (`Blanc/Uniswap/V4/Headline/FeesOwed.lean:379`) | Accumulates intervening credits in effect order. |

## Uses of the shared API

The runtime lift `Blanc.Lift.UniswapV4.PoolManager.lift` (`Blanc/Lift/UniswapV4/PoolManager/Lift.lean:31`) uses
`Blanc.Lift.lift_sound_located` (`Blanc/Lift/Sound.lean:1552`) with the program's call and static-call law. The
constructor lift `Blanc.Lift.UniswapV4.PoolManagerCreation.lift` (`Blanc/Lift/UniswapV4/PoolManagerCreation/Lift.lean:23`) uses
`Blanc.Lift.lift_sound_noMessage` (`Blanc/Lift/Sound.lean:1578`). Both start at program counter zero and require an
execution ending in a stop or revert. Neither lift asserts that a call will
succeed.

- [SolvencyLocalWithin](../../Blanc/Uniswap/V4/Proof/SolvencyLocalWithin.lean)
  proves `within_of_local_spine` for a persistent-state observation on a
  finishing local frame. Bound each edge's fall by its allotted charge.
  The sum of the spine's charges suffices for the call view, and the last
  observation agrees with the committed exit.

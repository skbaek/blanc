# Deployed-bytecode claim map

A liquidity provider who reads a position at a block boundary can ask three
different questions. Does the pool have enough to pay? What can change
before the request executes? What reaches the chosen recipient?
The answers depend on different observations. The
[Protocol-contract corpus](PROTOCOL_CONTRACT_CORPUS.md) groups them by
contract and links the precise statements to their proofs.

These are theorems about execution in Jaune's model. This map is **not a
deployment audit**. See [the security policy](../SECURITY.md) and the
[earlier protocol results at their original revision](https://github.com/skbaek/blanc/blob/e639011289b6edb1f57131d1da32f7d4f1f7b287/docs/DEPLOYED_BYTECODE_CLAIM_MAP.md).

## 1. How to read this map

Start with the contract in section 5. Each entry explains the claim and
its limits, and cites the definition and proof by name and source line.
In particular, a credit inside an open session and a transfer to a
recipient are different conclusions.

For the signed withdrawal, the request fixes the amount, destination,
price protection, deadline, fees and gas. The transaction also depends on
the chain and the account nonce at its turn in the block. The matching-key
corollary shows that an accepted signature exists for that transaction.
The restrictions on the attempted withdrawal apply to that same execution.

## 2. Artifacts

The family tables identify installed runtime bytes by mainnet address,
length and Keccak-256. The PoolManager page also identifies the constructor
input and the address inserted in the returned code. A modeled deployment
does not by itself prove that a block containing it was accepted.

[USDC and system calls](claim-map/uniswap-v4-usdc.md#system-calls) identifies
the two supporting system runtimes by address, length and SHA-256.
They are used to establish what happens before the transactions in a block.
The role of a runtime in this argument is separate from a theorem about the
protocol served by that runtime.

## 3. Trust base

- Lean toolchain `v4.35.0` checks the proofs in the kernel.
- Jaune revision `befca9c839b82f72806b5fcb3729a0b42b8634a7` supplies the
  executable EVM and transaction semantics. Their correspondence with the
  network is a trust assumption.
- The manager history covers Cancun, Prague, Osaka, BPO1 and BPO2.
  **Amsterdam is not covered.** The USDC history also needs earlier
  mainnet records going back to Byzantium. The distinction matters for
  account deletion and the availability of instructions.

## 4. Premise classes

| Kind | What the reader must establish |
|---|---|
| State | The named addresses, code, storage and balances at the specified boundaries. |
| History | One linked sequence of executions and the required earlier events. |
| Conduct | Restrictions on what owners, delegates and other participants do during the relevant span. |
| Currency | How transfers and balance inquiries behave, including calls into other code. |
| Environment | The applicable fork, block prefix, admission conditions, execution gas and call depth. |
| Separation | Distinctness of the specified storage locations and the required zero-address conditions. |
| Market | Principal at removal meets the request's minima before the deadline. |

## 5. Per contract

- [ALMProxy](claim-map/alm-proxy.md)
- [PoolManager](claim-map/uniswap-v4-pool-manager.md)
- [PositionManager](claim-map/uniswap-v4-position-manager.md)
- [USDC](claim-map/uniswap-v4-usdc.md)

## 6. Summary matrix

| Question | Where to start | Limit |
|---|---|---|
| Can the pool cover the obligations? | [PoolManager](claim-map/uniswap-v4-pool-manager.md) | Locked observations, with currency rules for tokens. |
| What fees accrued? | [PoolManager](claim-map/uniswap-v4-pool-manager.md) | The interval result requires no effective liquidity change call on the position. |
| Did the requested position change occur? | [PositionManager](claim-map/uniswap-v4-position-manager.md) | A requested change alone does not determine the payer's net cost. |
| Can the owner withdraw and receive payment? | [PositionManager](claim-map/uniswap-v4-position-manager.md) | A qualifying request at a specified landing under the stated conditions. |
| What if the token accepts signed transfers? | [USDC](claim-map/uniswap-v4-usdc.md) | Specific deployment history, configuration, authority and signature assumptions. |
| Can a controller withdraw through a holder contract? | [ALMProxy](claim-map/alm-proxy.md) | The specified direct call through that deployed proxy. |

## 7. Disclosures and limits

A successful ether payment carries value into a call. The recipient may spend
it immediately. A token payment requires the specified balance increase across
the transfer. Neither conclusion fixes the recipient's balance at block end.

The signature existence proof is mathematical. It does not give anyone
the key or guarantee inclusion. **Never use its fixed nonce witnesses for
real signatures.** The hash separation assumptions are explicit. A
heuristic bound on accidental collisions cannot discharge them in Lean.

The position 484266 example concerns a recorded ETH/USDC withdrawal.
Its execution trace is not chained to a proof of every earlier mainnet
block. The example still requires the linked history and observations
specified in the application theorem. Synthetic controls exercise failure
cases. Live provider queries are not reproduced by any gate.

## 8. Axiom guarantee

The library audit walks the dependencies of every constant in every
imported Blanc module. It checks that all Blanc modules are reached and
allows only `propext`, `Classical.choice` and `Quot.sound`. Individual
proof files may also check exact sets for named results.

**The 0 stricter claims** below count only rows in the central audit file.

| # | Declaration | Exact set | Stated by |
|---|---|---|---|

The leaf search checks which theorems have no recorded use under the
[audit rules](../scripts/GATES.md#leaf-audit). The [checked-in inventory](../scripts/leaf-count.json)
lists 1974 leaf results (1908 public, 66 private).
This statistic measures dependency structure. The matrix in section 6
describes what a holder can conclude.

## 9. Named premises and definitions

The contract files give the protocol-specific premises. These shared
definitions explain how to read the histories, storage and signatures.

| Name | Declaration | Role |
|---|---|---|
| `Point` | `Blanc.Chain.Point` (`Blanc/Chain/History.lean:51`) | One observed step, carrying its world and block index. |
| `stateWorld` | `Blanc.Chain.stateWorld` (`Blanc/Chain/History.lean:87`) | Embeds persistent state with empty transaction-local storage and write tracking. |
| `tipPoint` | `Blanc.Chain.tipPoint` (`Blanc/Chain/History.lean:251`) | Marks the state observed at the end of a block. |
| `eventPoint` | `Blanc.Chain.eventPoint` (`Blanc/Chain/History.lean:116`) | Constructs a history point, including the effect of undoing a failed child. |
| `settledWorld` | `Blanc.Chain.settledWorld` (`Blanc/Chain/History.lean:155`) | World after top-level call settlement. |
| `rootPoints` | `Blanc.Chain.rootPoints` (`Blanc/Chain/History.lean:167`) | Observations belonging to one top-level execution. |
| `txPoints` | `Blanc.Chain.txPoints` (`Blanc/Chain/History.lean:202`) | Observations for a transaction including settlement. |
| `sysPoints` | `Blanc.Chain.sysPoints` (`Blanc/Chain/History.lean:220`) | Observations for a protocol system call. |
| `fromBlock` | `Blanc.Chain.fromBlock` (`Blanc/Chain/HistoryFromBlock.lean:31`) | History obtained by starting at a selected block boundary. |
| `mainnetHistoryForks` | `Blanc.Chain.mainnetHistoryForks` (`Blanc/Chain/ForkHistory.lean:96`) | Concrete fork records available to the historical token argument. |
| `wordOf` | `Blanc.Chain.wordOf` (`Blanc/Chain/Slots.lean:18`) | Unsigned integer represented in a 32-byte word. |
| `addrWord` | `Blanc.Chain.addrWord` (`Blanc/Chain/Slots.lean:21`) | Address padded to a 32-byte word. |
| `intWord` | `Blanc.Chain.intWord` (`Blanc/Chain/Slots.lean:24`) | Signed integer represented in two’s complement. |
| `keccakN` | `Blanc.Chain.keccakN` (`Blanc/Chain/Slots.lean:28`) | Interprets a Keccak digest as a natural number. |
| `hashSlot` | `Blanc.Chain.hashSlot` (`Blanc/Chain/Slots.lean:31`) | Storage index derived by adding an offset modulo 2²⁵⁶. |
| `mapPre` | `Blanc.Chain.mapPre` (`Blanc/Chain/Slots.lean:34`) | Mapping key followed by the base slot word, before hashing. |
| `bits` | `Blanc.Chain.bits` (`Blanc/Chain/Slots.lean:43`) | Extracts a field from a packed storage word. |
| `wordAddr` | `Blanc.Chain.wordAddr` (`Blanc/Chain/Slots.lean:46`) | Reads an address from the low 160 bits. |
| `selector` | `Blanc.Chain.selector` (`Blanc/Chain/Slots.lean:49`) | First four bytes of a function signature hash. |
| `calldataWord` | `Blanc.Chain.calldataWord` (`Blanc/Chain/Slots.lean:55`) | Reads the selected argument word after the selector. |
| `pointAddress` | `Blanc.Chain.Secp256k1.pointAddress` (`Blanc/Chain/Secp256k1/Recover.lean:40`) | Derives the Ethereum address of a public point. |
| `addressOf` | `Blanc.Chain.Secp256k1.addressOf` (`Blanc/Chain/Secp256k1/Recover.lean:47`) | Derives the address corresponding to a scalar. |
| `IsEoa` | `Blanc.Chain.Secp256k1.IsEoa` (`Blanc/Chain/Secp256k1/Recover.lean:54`) | A valid scalar derives the address. Key custody is a separate matter. |
| `sigBytes` | `Blanc.Chain.Secp256k1.sigBytes` (`Blanc/Chain/Secp256k1/TxSigning.lean:28`) | Canonical byte encoding of a signature scalar. |
| `signedTx` | `Blanc.Chain.Secp256k1.signedTx` (`Blanc/Chain/Secp256k1/TxSigning.lean:37`) | Fills the transaction’s signature fields. |
| `eip1559SigningHash` | `Blanc.Chain.Secp256k1.eip1559SigningHash` (`Blanc/Chain/Secp256k1/TxSigning.lean:41`) | Signing digest on the fee-market transaction domain. |
| `exists_eip1559_signature` | `Blanc.Chain.Secp256k1.exists_eip1559_signature` (`Blanc/Chain/Secp256k1/Signing.lean:38`) | A matching scalar suffices for the existence of an accepted signature. |

## 10. Checking this document

- `scripts/check-deployed-claim-map.sh` checks the citations, runtime data,
  fork scope, axiom table, leaf count and required disclosures against the
  repository.
- `scripts/check-claims.sh` type-checks each statement against its proof.
  `scripts/check-claim-hash.sh` also compares the definitions the statements
  depend on with their recorded hashes.
- `scripts/check-protocol-contract-corpus.sh` connects the reader-facing
  matrix to those theorem names and pins.
- `scripts/check.sh` checks the axiom union and leaf census.

import Blanc.Uniswap.V4.Headline.WithdrawalCall

/-!
# Uniswap v4 withdrawal through a contract that holds the position (first drafts)

Two statements, both **statements only**, drafted on 2026-12-10 for the user's review. Neither is
approved and neither is proved. Each is to follow from the call statement
(`v4_withdraws_in_call_headline`) and a walk of the holder's code.

* `v4_withdraws_through_alm_proxy`: a call of `ALMProxy.doCall` by an account with the proxy's
  `CONTROLLER` role, forwarding the withdrawal request for a position the proxy may act on.
  `ALMProxy` at `0x1601843c5e9bc251a3272907010afa41fa18347e` held 46.3% of the position manager's
  liquidity by the goal's estimate.
* `v4_withdraws_through_safe`: a call of `execTransaction` on a Safe (version 1.4.1, no guard),
  carrying the withdrawal request for a position the Safe may act on, signed or approved by as
  many owners as the Safe's threshold. Safes held at least 5.2% by the same estimate.

## What was read, and where

* `ALMProxy`: the source verified on Sourcify as an exact match for the address (compiler 0.8.21),
  read on 2026-12-10. `doCall(address,bytes)` checks the caller's `CONTROLLER` role and forwards
  the data to the target with OpenZeppelin's `functionCall`: a call with no value, which reverts
  with the target's reason if the target fails. Roles are OpenZeppelin `AccessControl`'s, at
  storage slot 0. The runtime is 2,373 bytes; its Keccak-256 hash, computed from Sourcify's copy
  and from `eth_getCode` at a public node, is `almProxyCodeHash`.
* Safe: the singleton at `0x41675C099F32341bf84BFc5382aF534df5C7461a`, verified on Sourcify as an
  exact match (`Safe`, compiler 0.7.6), read the same day. Of nine Safe holders sampled from the
  census, six point at this singleton, two at the 1.3.0 singleton and one at a 1.5.0 one; none has
  a guard. Their proxies have one of three runtimes, which differ in the compiler's trailing
  metadata.

## Choices to judge

* **Each signer signs in one of two ways** (user's decision, 2026-12-10): off chain, with an
  ECDSA signature over the Safe's hash of the transaction; or on chain, by sending the transaction
  or by having called `approveHash` for it. In a sample of 49 recent transactions of seven Safe
  holders, 47 carried at least one signature made off chain, and every other signature was the
  sender's. The Safe's two other ways (a contract's signature, and `eth_sign`) did not occur and
  are left out.
* **A signature made off chain is good when the recovery function gives the owner**
  (`RecoversTo`): Jaune's `secp256k1.recover`, under the conditions its recovery precompile checks.
  A signer settles it by running the recovery.
* **The Safe's payment fields are zero** (`safeTxGas`, `baseGas`, `gasPrice`, `gasToken`,
  `refundReceiver`). Then the Safe passes on all the gas it has less 2,500, and fails as a whole if
  the withdrawal fails.
* **Only Safe 1.4.1** with one of the three proxy runtimes seen.
* **The holder's code is named by its hash.** The code enters the tree with the proof, and the
  premise then names the code itself.
* **What the holder's state must be is asked where the call starts**, as in the call statement.
  How a reading at a block's end reaches there (nobody changes the Safe's owners, threshold or
  nonce first; nobody revokes the role) is conduct, to be added when these are made statements for
  a reader at a block's end.

## What was not read

The controllers that hold `ALMProxy`'s `CONTROLLER` role today, and the requests they build. The
statement says what such an account can do through the proxy, not what the present controllers
do.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-! ## 1. The withdrawal call a holder's code makes -/

/-- **`inner` is a call to the position manager that account `a`'s code makes inside `outer`**:
one of the calls tried inside `outer`, sent by `a`, a plain call to the position manager running
its code. -/
def RequestBy (outer : CallTried) (a : Address) (inner : CallTried) : Prop :=
  inner ∈ callsTried outer.before outer.made.inside ∧ sentBy inner.made.call = a ∧
    IsPlainCallTo inner.made.call Posm.addr ∧ Lp.RunsPosm inner.made.call.message.context

/-- **What is asked of others inside the holder's call**, for each call to the position manager
the holder `a` makes in it: the call statement's three premises.

1. Inside it nobody who may act on the position touches it, and no call comes from the zero
   address. Conduct, and virtually certain.
2. Each currency of the pool behaves. The token; for ether, virtually certain and the recipient.
3. The hash premise. Virtually certain. -/
def BehavesInside (books : RuleBooks) (hist : History) (freshAt : Nat)
    (landing : BlockInProgress hist) (execution : TopLevel.Execution) (held : Holding) (ask : Ask)
    (depth : Nat) (outer : CallTried) (a : Address) : Prop :=
  ∀ inner, RequestBy outer a inner →
    UntouchedInside held.t inner.made.attempt ∧
    CurrenciesBehave books hist freshAt landing inner held ask depth
      (PlainAt inner.made.call.start ask.recipient) ∧
    WithdrawalSlotsApart hist inner.made.call.start held.t a
      (didSoFar landing ++ [allTried execution])

/-- **The withdrawal is made through the holder's call.**

1. The holder's call succeeds.
2. Its code made a call to the position manager in which the withdrawal is made
   (`WithdrawnIn`). -/
def WithdrawnThrough (books : RuleBooks) (held : Holding) (ask : Ask) (outer : CallTried)
    (a : Address) : Prop :=
  succeeded outer.made.call.result = true ∧
    ∃ inner, RequestBy outer a inner ∧
      WithdrawnIn books held ask inner.made.call.result inner.made.kept

/-! ## 2. Through `ALMProxy` -/

/-- `ALMProxy`'s address on mainnet. -/
def almProxy : Address := 0x1601843c5e9bc251a3272907010afa41fa18347e

/-- The Keccak-256 hash of `ALMProxy`'s runtime (2,373 bytes). -/
def almProxyCodeHash : Nat :=
  0xb1265d0c701f7f2892e7cf370fadbdc3e48cd4585acf8b89a2f9fe69f38e6331

/-- `doCall(address,bytes)`. -/
def selDoCall : Nat := selector "doCall(address,bytes)"

/-- **The call `doCall(target, data)`.** -/
def doCallData (target : Address) (data : Bytes) : Bytes :=
  (wordOf selDoCall).drop 28 ++ addrWord target ++ wordOf 64 ++ Lp.abiBytes data

/-- The proxy's controller role: `keccak256("CONTROLLER")`. -/
def almControllerRole : Nat := keccakN (asciiBytes "CONTROLLER")

/-- **Account `a` has the proxy's `CONTROLLER` role in world `w`** (`hasRole(CONTROLLER, a)`). -/
def HasControllerRole (w : World) (a : Address) : Prop :=
  bits (sload almProxy w
    (hashSlot (mapPre (addrWord a) (hashSlot (mapPre (wordOf almControllerRole) 0) 0)) 0)) 0 8 ≠ 0

/-- **The call asks `ALMProxy` to forward the withdrawal request.** Chosen, by the controller.

1. It is a plain call to `ALMProxy`.
2. `ALMProxy`'s code is what runs.
3. Its data is `doCall` with the position manager and the withdrawal request.
4. It is given at least the gas figure.
5. It leaves each paying call at least `depth` call levels: the proxy uses one more than a call
   straight to the position manager.
6. The ask fits the position as read. -/
def AsksAlmProxy (gasFigure : Lp.GasFigure) (held : Holding) (ask : Ask) (depth : Nat)
    (made : Call) : Prop :=
  IsPlainCallTo made almProxy ∧ keccakN made.message.context.code.toList = almProxyCodeHash ∧
    made.message.context.calldata =
      doCallData Posm.addr (requestFor held ask.amount ask.recipient) ∧
    gasFigure made.message.context.block.fork held.subscribed ask.gas ≤ made.message.gas ∧
    depth + 6 ≤ made.message.context.depthLeft ∧ AskFits held ask

/-- **Uniswap v4: a withdrawal through `ALMProxy` succeeds.** A call of `ALMProxy.doCall` by an
account with the `CONTROLLER` role, forwarding the withdrawal request for a position `ALMProxy`
may act on, succeeds, and the withdrawal is made.

The statement, part by part, with how each is settled:

1. `UnderManagerForks`. Read.
2. `ContractsInPlace`. Read.
3. `TriedInNext`: `c` is a call tried in the next transaction of a block in progress.
4. `AsksAlmProxy`: the call asks `ALMProxy` to forward the request. Chosen, by the controller.
5. `HasControllerRole`: where the call starts its sender has the role. Read, and conduct of the
   role's admin until then.
6. `ReadyAt`: where the call starts the position is as read, `ALMProxy` may act on it, and both
   contracts are at rest. Read and conduct until then; the caller, for the two locks.
7. `BehavesInside`: what is asked of others inside the call.
8. `WithdrawnThrough`: the call succeeds, and the withdrawal is made in it.

**Statement only**: `gasFigure` is a parameter until the walks deliver it. -/
def v4_withdraws_through_alm_proxy (gasFigure : Lp.GasFigure) : Prop :=
  ∀ -- The chain so far, and the two blocks at whose ends the manager and the position manager
    -- are read fresh.
    (hist : History) (freshAt posmFreshAt : Nat)
    -- The position as read where the call starts, what is asked for, and the call depth left to
    -- each paying call.
    (held : Holding) (ask : Ask) (depth : Nat)
    -- The block in progress, its next transaction, and the run of that transaction's call.
    (landing : BlockInProgress hist) (tx : Jaune.Transaction) (admitted : Transaction.Admitted)
    (execution : TopLevel.Execution)
    -- The call to `ALMProxy`, with what the transaction had done before it.
    (c : CallTried),
    UnderManagerForks hist → ContractsInPlace hist freshAt posmFreshAt →
    TriedInNext landing tx admitted execution c →
    AsksAlmProxy gasFigure held ask depth c.made.call →
    HasControllerRole c.made.call.start (sentBy c.made.call) →
    ReadyAt c.made.call.start held almProxy →
    -- For any rule books for the pool's two currencies:
    ∀ books : RuleBooks,
      BehavesInside books hist freshAt landing execution held ask depth c almProxy →
      WithdrawnThrough books held ask c almProxy

/-! ## 3. Through a Safe -/

/-- The Safe 1.4.1 singleton's address on mainnet. -/
def safeSingleton : Address := 0x41675C099F32341bf84BFc5382aF534df5C7461a

/-- The Keccak-256 hash of the Safe 1.4.1 singleton's runtime (23,579 bytes). -/
def safeSingletonCodeHash : Nat :=
  0x1fe2df852ba3299d6534ef416eefa406e56ced995bca886ab7a553e6d0c5e1c4

/-- The Keccak-256 hashes of the three Safe proxy runtimes seen among the holders. Each delegates
every call to the singleton its slot 0 names. -/
def safeProxyCodeHashes : List Nat :=
  [0xaea7d4252f6245f301e540cfbee27d3a88de543af8e49c5c62405d5499fab7e5,
   0xd7d408ebcd99b2b70be43e20253d6d92a8ea8fab29bd3be7f55b10032331fb4c,
   0xb89c1b3bdf2cf8827818646bce9a8f6e372885f8c55e5c07acbd307cb133b000]

/-- The slot of a Safe's guard: `keccak256("guard_manager.guard.address")`. -/
def safeGuardSlot : Nat := 0x4a204f620c8c5ccdca3fd54d003badd85ba500436a431f0cbda4f558c93c34c8

/-- A Safe's domain type hash: `EIP712Domain(uint256 chainId,address verifyingContract)`. -/
def safeDomainTypeHash : Nat :=
  0x47e79534a245952e8b16893a336b85a3d9ea9fa8c573f3d803afb92a79469218

/-- A Safe's transaction type hash (`SAFE_TX_TYPEHASH`). -/
def safeTxTypeHash : Nat := 0xbb8310d486368db6bd6f849402fdd73ad53d316b5a4b2644ad6efe0f941286d8

/-- **The hash a Safe's owners approve** for a call of `target` with `data`, with no value and every
payment field zero, at the Safe's nonce `nonce` (`getTransactionHash`). -/
def safeTxHash (chainId : Nat) (safe target : Address) (data : Bytes) (nonce : Nat) : Nat :=
  let domain := keccakN (wordOf safeDomainTypeHash ++ wordOf chainId ++ addrWord safe)
  let body := keccakN (wordOf safeTxTypeHash ++ addrWord target ++ wordOf 0 ++ wordOf (keccakN data) ++
    wordOf 0 ++ wordOf 0 ++ wordOf 0 ++ wordOf 0 ++ wordOf 0 ++ wordOf 0 ++ wordOf nonce)
  keccakN ([0x19, 0x01] ++ wordOf domain ++ wordOf body)

/-- **How one owner signs a Safe transaction.** -/
inductive SafeSigner where
  /-- On chain: the owner sends the transaction, or has called `approveHash` for it. -/
  | approved (owner : Address)
  /-- Off chain: the owner's ECDSA signature `(v, r, s)` over the transaction's hash. -/
  | signed (owner : Address) (v : Nat) (r s : U256)

/-- The owner who signs. -/
def SafeSigner.owner : SafeSigner → Address
  | .approved owner => owner
  | .signed owner _ _ _ => owner

/-- **A signer's 65 bytes in the Safe's signatures**: for an approved hash, the owner's address, a
zero word, and the byte `1`; for a signature, `r`, `s`, and the byte `v`. -/
def SafeSigner.bytes : SafeSigner → Bytes
  | .approved owner => addrWord owner ++ wordOf 0 ++ [1]
  | .signed _ v r s => r.toBytes ++ s.toBytes ++ [v.toUInt8]

/-- **The Safe's signatures**: the signers' bytes, in order. -/
def safeSignatures (signers : List SafeSigner) : Bytes := signers.flatMap SafeSigner.bytes

/-- **The signature `(v, r, s)` over hash `h` recovers to account `a`**, as the recovery
precompile (address `1`) finds it: `v` is 27 or 28, `r` and `s` are not zero and are below the
curve's order, and recovery gives `a`. -/
def RecoversTo (h v : Nat) (r s : U256) (a : Address) : Prop :=
  (v = 27 ∨ v = 28) ∧ r ≠ 0 ∧ s ≠ 0 ∧ r < secp256k1.curveOrder.toU256 ∧
    s < secp256k1.curveOrder.toU256 ∧
    secp256k1.recover h.toU256 (decide (v = 28)) r s = some a

/-- `execTransaction(...)`. -/
def selExecTransaction : Nat :=
  selector "execTransaction(address,uint256,bytes,uint8,uint256,uint256,uint256,address,address,bytes)"

/-- **The call `execTransaction(target, 0, data, Call, 0, 0, 0, 0, 0, signatures)`.** -/
def execTransactionData (target : Address) (data signatures : Bytes) : Bytes :=
  (wordOf selExecTransaction).drop 28 ++ addrWord target ++ wordOf 0 ++ wordOf 320 ++
    wordOf 0 ++ wordOf 0 ++ wordOf 0 ++ wordOf 0 ++ wordOf 0 ++ wordOf 0 ++
    wordOf (320 + (Lp.abiBytes data).length) ++ Lp.abiBytes data ++ Lp.abiBytes signatures

/-- **In world `w` account `a` is an owner of the Safe** (`isOwner(a)`). -/
def IsSafeOwner (w : World) (safe a : Address) : Prop :=
  a ≠ 0 ∧ a ≠ 1 ∧ wordAddr (sload safe w (hashSlot (mapPre (addrWord a) 2) 0)) ≠ 0

/-- **In world `w` owner `a` has approved hash `h`** (`approvedHashes(a, h)`). -/
def HasApproved (w : World) (safe a : Address) (h : Nat) : Prop :=
  sload safe w (hashSlot (mapPre (wordOf h) (hashSlot (mapPre (addrWord a) 8) 0)) 0) ≠ 0

/-- **In world `w` the Safe is a Safe 1.4.1 with no guard.**

1. Its slot 0 names the 1.4.1 singleton.
2. The code at the singleton's address is the 1.4.1 runtime.
3. It has no guard. -/
def IsPlainSafe (w : World) (safe : Address) : Prop :=
  wordAddr (sload safe w 0) = safeSingleton ∧
    keccakN (w.state.getCode safeSingleton).toList = safeSingletonCodeHash ∧
    sload safe w safeGuardSlot = 0

/-- **The signer stands behind hash `h`**, for a transaction sent by `sender`, in world `w`: an
owner signing on chain is the sender or has approved the hash; an owner signing off chain gave a
signature that recovers to it. -/
def SafeSigner.Approves (w : World) (safe sender : Address) (h : Nat) : SafeSigner → Prop
  | .approved owner => owner = sender ∨ HasApproved w safe owner h
  | .signed owner v r s => RecoversTo h v r s owner

/-- **In world `w` the signers carry the Safe's threshold for hash `h`, sent by `sender`.**

1. There are as many signers as the Safe's threshold, and at least one.
2. They are in ascending order of address, as the Safe asks.
3. Each is an owner.
4. Each stands behind the hash: by a signature made off chain, by being the sender, or by having
   approved the hash on chain. -/
def SignersApprove (w : World) (safe sender : Address) (signers : List SafeSigner) (h : Nat) :
    Prop :=
  (signers.length = sload safe w 4 ∧ 0 < signers.length) ∧
    signers.Pairwise (fun a b => a.owner.toU256.toNat < b.owner.toU256.toNat) ∧
    (∀ a ∈ signers, IsSafeOwner w safe a.owner) ∧
    ∀ a ∈ signers, a.Approves w safe sender h

/-- **Where the call starts the Safe is ready to execute the request.** How it is settled: read
from the Safe's storage, the owners' signatures checked by running the recovery, and conduct of the
owners until the call (no other transaction of the Safe first, no change of owners, threshold,
guard or singleton).

1. It is a Safe 1.4.1 with no guard.
2. The signers carry its threshold for the hash of the request at the Safe's nonce. -/
def SafeReady (made : Call) (safe : Address) (signers : List SafeSigner) (request : Bytes) : Prop :=
  IsPlainSafe made.start safe ∧
    SignersApprove made.start safe (sentBy made) signers
      (safeTxHash made.message.context.block.chainId.toNat safe Posm.addr request
        (sload safe made.start 5))

/-- The gas figure for a withdrawal through a Safe: one number per fork for the whole call, from
whether the position has a subscriber, the gas each paying call is given, and the number of
signers. -/
abbrev SafeGasFigure : Type := Fork → Bool → Lp.PayGas → (signers : Nat) → Nat

/-- **The call asks the Safe to execute the withdrawal request.** Chosen, by the sender.

1. It is a plain call to the Safe.
2. The code that runs is one of the Safe proxy runtimes.
3. Its data is `execTransaction` with the position manager, the withdrawal request, and the
   signers' signatures.
4. It is given at least the gas figure.
5. It leaves each paying call at least `depth` call levels: the Safe's proxy and its singleton
   use two more than a call straight to the position manager.
6. The ask fits the position as read. -/
def AsksSafe (gasFigure : SafeGasFigure) (safe : Address) (signers : List SafeSigner) (held : Holding)
    (ask : Ask) (depth : Nat) (made : Call) : Prop :=
  IsPlainCallTo made safe ∧ keccakN made.message.context.code.toList ∈ safeProxyCodeHashes ∧
    made.message.context.calldata = execTransactionData Posm.addr
      (requestFor held ask.amount ask.recipient) (safeSignatures signers) ∧
    gasFigure made.message.context.block.fork held.subscribed ask.gas signers.length ≤
      made.message.gas ∧
    depth + 7 ≤ made.message.context.depthLeft ∧ AskFits held ask

/-- **Uniswap v4: a withdrawal through a Safe succeeds.** A call of `execTransaction` on a Safe
1.4.1 with no guard, carrying the withdrawal request for a position the Safe may act on, signed or
approved by as many owners as the Safe's threshold, succeeds, and the withdrawal is made.

The statement, part by part, with how each is settled:

1. `UnderManagerForks`. Read.
2. `ContractsInPlace`. Read.
3. `TriedInNext`: `c` is a call tried in the next transaction of a block in progress.
4. `AsksSafe`: the call asks the Safe to execute the request. Chosen, by the sender.
5. `SafeReady`: where the call starts the Safe is ready. Read; the signatures by running the
   recovery; and conduct of its owners.
6. `ReadyAt`: where the call starts the position is as read, the Safe may act on it, and both
   contracts are at rest. Read and conduct until then; the caller, for the two locks.
7. `BehavesInside`: what is asked of others inside the call.
8. `WithdrawnThrough`: the call succeeds, and the withdrawal is made in it.

**Statement only**: `gasFigure` is a parameter until the walks deliver it. -/
def v4_withdraws_through_safe (gasFigure : SafeGasFigure) : Prop :=
  ∀ -- The chain so far, and the two blocks at whose ends the manager and the position manager
    -- are read fresh.
    (hist : History) (freshAt posmFreshAt : Nat)
    -- The position as read where the call starts, what is asked for, and the call depth left to
    -- each paying call.
    (held : Holding) (ask : Ask) (depth : Nat)
    -- The Safe, and the owners who sign, each off chain or on chain, in ascending order of address.
    (safe : Address) (signers : List SafeSigner)
    -- The block in progress, its next transaction, and the run of that transaction's call.
    (landing : BlockInProgress hist) (tx : Jaune.Transaction) (admitted : Transaction.Admitted)
    (execution : TopLevel.Execution)
    -- The call to the Safe, with what the transaction had done before it.
    (c : CallTried),
    UnderManagerForks hist → ContractsInPlace hist freshAt posmFreshAt →
    TriedInNext landing tx admitted execution c →
    AsksSafe gasFigure safe signers held ask depth c.made.call →
    SafeReady c.made.call safe signers (requestFor held ask.amount ask.recipient) →
    ReadyAt c.made.call.start held safe →
    -- For any rule books for the pool's two currencies:
    ∀ books : RuleBooks,
      BehavesInside books hist freshAt landing execution held ask depth c safe →
      WithdrawnThrough books held ask c safe

end Blanc.V4.Headline

/-! ## A check on a signature made in practice

The first signature of mainnet transaction
`0xd043b5668995ffbd445de36f754b4ef3ecc46261fcc187b8d3ce4922fdf27d98`, an `execTransaction` of the
Safe at `0x6cb5094cfe45ee97938702637478fe7146a8fa0f`, over the hash that transaction's
`ExecutionSuccess` event records, recovers under `secp256k1.recover` to one of that Safe's five
owners. So `RecoversTo` is what a signature made by the Safe app satisfies (`v` was 27). -/

open Jaune in
#guard ((secp256k1.recover
    (0x8169af94545691d17c40bf17136281fb83ffb9c866843ac7f220cb603a9fc0ad : Nat).toU256 false
    (0xcbb7f802b68cf6955e8ce04efbcea847897d4aa83347dcb97277e152d191c831 : Nat).toU256
    (0x2a476a54a4745c3e7d49c6d2fdbd2830a985f74ae577ddf5b13695a5ac2dc069 : Nat).toU256).map
      (·.toU256.toNat)).any
  (· ∈ [0x912167042a81806bb037ef12b07acadfa5afa50f, 0xa75739d08dae3c5ce18951776ac3642035bbe0a3,
    0xcad56fae244546d0a53e8afe285acd37a49e2760, 0x7f071693d0995de5ddbca6e468c07630ccced449,
    0x697dc983a570b5b8c119ead0e6c79eb4363a768e])

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_withdraws_through_alm_proxy
#assert_surface_clean Blanc.V4.Headline.v4_withdraws_through_safe

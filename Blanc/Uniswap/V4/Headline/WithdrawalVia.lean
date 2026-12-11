import Blanc.Uniswap.V4.Headline.WithdrawalCall

/-!
# Uniswap v4 withdrawal through a contract that holds the position (first drafts)

Two statements, both **statements only**, for the user's review. Neither is approved and neither is
proved. Each is to follow from the call statement (`v4_withdraws_in_call_headline`) and a walk of
the holder's code.

* `v4_withdraws_through_safe`, for a reader at a block's end: a Safe (version 1.4.1, no guard) owns
  the position, and a transaction to it carries `execTransaction` with the withdrawal request,
  signed or approved by as many owners as the Safe's threshold. Safes held at least 5.2% of the
  position manager's liquidity by the goal's estimate. **Parked by the user on 2026-12-11**: no
  longer an outcome of the Uniswap goal; it stays here as the starting point of the parked goal
  `blanc-uniswap-v4-safe-holder-v1`, and the holder pass of that day left it unchanged.
* `v4_withdraws_through_alm_proxy`, for a call: a call of `ALMProxy.doCall` by an account with the
  proxy's `CONTROLLER` role, forwarding the withdrawal request for a position the proxy owns.
  `ALMProxy` at `0x1601843c5e9bc251a3272907010afa41fa18347e` held 46.3% by the same estimate.

## What the second review changed (2026-12-10)

* **`ALMProxy` owns the position**, and its call is made where no frame of the manager is in
  progress: both come with the call statement's `ReadyAt` (`Headline/WithdrawalCall.lean` says
  why).
* **The comment on the Safe's conduct premise** (`SafeSideConduct`) said that owners who execute
  no other transaction of the Safe, with no module enabled, make it true alone. That holds of the
  Safe's own readiness, and not of its first part when the Safe approved an address for the
  position or named an operator earlier: those accounts are asked the same conduct. The comment
  now says so.
* **The `ALMProxy` statement concludes about what its call kept** (`WithdrawnThrough`). The draft
  found the withdrawal among the calls *tried* inside the proxy's call. A call that was tried may
  sit under a call that failed, so the draft's conclusion could name a withdrawal that was undone
  while the proxy's call still succeeded. It now reads the calls kept through the return of the
  proxy's call, as the Safe statement's conclusion does. The premises still read what was tried.

## What changed on 2026-12-11

* **The `ALMProxy` statement's conduct** (`BehavesInside`, part 1) is the call statement's
  `TriedAsAsked`, which now asks `KeptAsReadInside`: the transaction statement's conduct
  (`KeptBy`, `NoPermitAccepted`) read over what outside code does inside the position manager's
  call. It asked `UntouchedInside` (`LeftAloneInside`). The Safe statement is parked and keeps
  `UntouchedInside`.
* **Its hash premises** (`BehavesInside`, part 3) are the call statement's `CallSlotsApart`, which
  adds the callers' hash premise (`CallersApartInside`, the transaction statement's
  `CallersApartThroughout` read over the call) to the position's.

## Why one is for a transaction and the other for a call

A Safe's owners send it a transaction, so the Safe statement is laid out as the withdrawal
statement is: what is read at a block's end, what is chosen, the conduct asked, and what is
virtually certain.

Nobody sends `ALMProxy` a transaction that it would act on: every account that has held its
`CONTROLLER` role is a contract (below). So the statement about it stays a step for a theorem
about a controller's code, with its premises about the world where the call starts labelled as the
caller's. The theorem that would use it is one about `MainnetController`, the controller in place:
a transaction by an account with that contract's `RELAYER` role to its
`decreaseLiquidityUniswapV4` makes the call this statement is about, for a position without a
subscriber, with the proxy as the recipient and the block's timestamp as the deadline. That
theorem would supply parts 5 and 6 of the statement and settle the controller's rate limit. It is
not planned: the role has passed to a new contract nine times in two years.

## What was read, and where

* `ALMProxy`: the source verified on Sourcify as an exact match for the address (compiler 0.8.21),
  read on 2026-12-10. `doCall(address,bytes)` checks the caller's `CONTROLLER` role and forwards
  the data to the target with OpenZeppelin's `functionCall`: a call with no value, which reverts
  with the target's reason if the target fails. The runtime is 2,373 bytes; its Keccak-256 hash,
  computed from Sourcify's copy and from `eth_getCode` at a public node, is
  `0xb1265d0c701f7f2892e7cf370fadbdc3e48cd4585acf8b89a2f9fe69f38e6331`.
* The role (2026-12-10, public endpoints): `CONTROLLER()` on the proxy returns
  `keccak256("CONTROLLER")`. From block 20,800,000 to block 26,595,515 the role was granted or
  revoked in 15 transactions (30 events), all sent by `0x3300f198988e4c9c63f75df86de36421f06af8c4`,
  itself a contract. Nine contracts held the role one after another, each but the first granted in
  the transaction that revoked the one before; a tenth was granted beside the ninth at block
  26,594,611; and six times the granting account took the role and gave it up within one
  transaction. All eleven accounts have code. For the two present holders the storage word at the
  slot `HasControllerRole` names is 1 and `hasRole` answers true; for three past holders both are
  0. So the roles are at slot 0, as OpenZeppelin's `AccessControl` lays them out.
* The two present holders, each verified on Sourcify as an exact match and read the same day:
  * `0xc953972cd006d1f12686fd7185c6d443b15900cd`, granted at block 26,478,389: `MainnetController`
    (compiler 0.8.25, 23,400 bytes). An account with its `RELAYER` role may call
    `decreaseLiquidityUniswapV4`, which has the proxy send the position manager
    `modifyLiquidities` with a decrease and a take of the pair: the proxy as the recipient, the
    minima the relayer gives, no hook data, and the block's own timestamp as the deadline. It
    never bundles an `unsubscribe`. It reads the proxy's balance of each currency by `balanceOf`
    before and after, which fails for ether, and then charges a rate limit by what the proxy
    received, failing as a whole if the limit is exceeded.
  * `0x27d6e586b81ec506b620d80dfd59eb810dc1e988`, granted at block 26,594,611: `Controller`
    (compiler 0.8.34, 6,336 bytes). It passes each call on by `DELEGATECALL` to a contract an
    admin wired to the call's selector. What those contracts send through the proxy was not read.
* Safe: the singleton at `0x41675C099F32341bf84BFc5382aF534df5C7461a`, verified on Sourcify as an
  exact match (`Safe`, compiler 0.7.6), read the same day; its runtime is 23,579 bytes with hash
  `0x1fe2df852ba3299d6534ef416eefa406e56ced995bca886ab7a553e6d0c5e1c4`. Of nine Safe holders
  sampled from the census, six point at this singleton, two at the 1.3.0 singleton and one at a
  1.5.0 one; none has a guard. Their proxies have one of three runtimes, which differ in the
  compiler's trailing metadata, with hashes
  `0xaea7d4252f6245f301e540cfbee27d3a88de543af8e49c5c62405d5499fab7e5`,
  `0xd7d408ebcd99b2b70be43e20253d6d92a8ea8fab29bd3be7f55b10032331fb4c` and
  `0xb89c1b3bdf2cf8827818646bce9a8f6e372885f8c55e5c07acbd307cb133b000`.

## Choices to judge

* **The request's deadline and minima are the ask's** (`Ask.deadline`, `Ask.min0`, `Ask.min1`;
  2026-12-11, widened). A transaction's deadline must not have passed in the block it lands in
  (`NotPastIn`), a call's in the block it runs in (`NotPast`); `MainnetController` names the
  timestamp of the block it runs in. The minima are asked to be met by the principal where the
  removal starts (`MinimaMet`), so the statement for `ALMProxy` covers the request the controller
  makes with any minima the relayer gives.
* **The holders' code is named by its bytes, as a parameter** (`SafeCode`, and `code` for
  `ALMProxy`). An account proof shows the hash of the code at an address; each statement is owed
  for the bytes with the hashes above. A premise that named a hash alone would give a proof nothing.
  The bytes enter the tree with the walk of each holder's code.
* **The Safe owns the position.** As in the withdrawal statement, where the sender is the owner: a
  Safe that is only approved can lose the approval to a permit the owner signed.
* **Each signer signs in one of two ways** (user's decision, 2026-12-10): off chain, with an
  ECDSA signature over the Safe's hash of the transaction; or on chain, by sending the transaction
  or by having called `approveHash` for it. In a sample of 49 recent transactions of seven Safe
  holders, 47 carried at least one signature made off chain, and every other signature was the
  sender's. The Safe's two other ways (a contract's signature, and `eth_sign`) did not occur and
  are left out.
* **A signature made off chain is good when the recovery function gives the owner**
  (`RecoversTo`): Jaune's `secp256k1.recover`, under the conditions its recovery precompile checks.
  A signer settles it by running the recovery.
* **Signature recovery must be in place.** The Safe checks a signature by calling address 1. Under
  the forks with EIP-7702, an account that has signed a delegation runs the code it names, and a
  call to address 1 would then run that code in place of the recovery. So the statement reads that
  no code is at address 1 and asks that no delegation signed by address 1 is included before the
  withdrawal: virtually certain, since nobody holds a key for address 1.
* **The Safe is kept ready by its own side** (`SafeKeptReady`): from the reading to the withdrawal,
  every call that runs as the Safe leaves its singleton, guard, owners, threshold, nonce and the
  approvals of this hash as read. That is conduct of the owners and of any module they enabled:
  they execute no other transaction of the Safe first.
* **The Safe's payment fields are zero** (`safeTxGas`, `baseGas`, `gasPrice`, `gasToken`,
  `refundReceiver`). Then the Safe passes on all the gas it has less 2,500, and fails as a whole if
  the withdrawal fails.
* **Only Safe 1.4.1** with one of the three proxy runtimes seen.
* **The Safe's own hash premise** (`SafeSlotsApart`): the Safe raises its nonce before it checks
  the signers, so the words it then reads (each signer's entry among the owners, and an approval
  made on chain) must not sit at the nonce's slot.

## What was not read

The rest of `MainnetController` (its role checks, its guard against re-entry, its rate limits),
the contracts wired into the second controller, and the nine controllers before them. The
statement says what an account with the role can do through the proxy. Which of it a controller
lets a relayer do is that controller's theorem.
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

/-! ## 2. Through a Safe, for a reader at a block's end -/

/-- The Safe 1.4.1 singleton's address on mainnet. -/
def safeSingleton : Address := 0x41675C099F32341bf84BFc5382aF534df5C7461a

/-- **The code a Safe runs**: the proxy at the Safe's own address, and the singleton the proxy
delegates every call to. -/
structure SafeCode where
  /-- The proxy's runtime: the code at the Safe's address. -/
  proxy : ByteArray
  /-- The Safe 1.4.1 singleton's runtime. -/
  singleton : ByteArray

/-- The slot of a Safe's guard: `keccak256("guard_manager.guard.address")`. -/
def safeGuardSlot : Nat := 0x4a204f620c8c5ccdca3fd54d003badd85ba500436a431f0cbda4f558c93c34c8

/-- A Safe's domain type hash: `EIP712Domain(uint256 chainId,address verifyingContract)`. -/
def safeDomainTypeHash : Nat :=
  0x47e79534a245952e8b16893a336b85a3d9ea9fa8c573f3d803afb92a79469218

/-- A Safe's transaction type hash (`SAFE_TX_TYPEHASH`). -/
def safeTxTypeHash : Nat := 0xbb8310d486368db6bd6f849402fdd73ad53d316b5a4b2644ad6efe0f941286d8

#guard keccakN (asciiBytes "guard_manager.guard.address") = safeGuardSlot
#guard keccakN (asciiBytes "EIP712Domain(uint256 chainId,address verifyingContract)") =
  safeDomainTypeHash
#guard keccakN (asciiBytes ("SafeTx(address to,uint256 value,bytes data,uint8 operation," ++
  "uint256 safeTxGas,uint256 baseGas,uint256 gasPrice,address gasToken,address refundReceiver," ++
  "uint256 nonce)")) = safeTxTypeHash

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

1. The code at its address is the proxy's.
2. Its slot 0 names the 1.4.1 singleton.
3. The code at the singleton's address is the singleton's.
4. It has no guard. -/
def IsPlainSafe (code : SafeCode) (w : World) (safe : Address) : Prop :=
  w.state.getCode safe = code.proxy ∧ wordAddr (sload safe w 0) = safeSingleton ∧
    w.state.getCode safeSingleton = code.singleton ∧ sload safe w safeGuardSlot = 0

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

/-- **A Safe, the transaction its owners sign, and the owners who sign it.** -/
structure SafeSigning where
  /-- The Safe. -/
  safe : Address
  /-- The Safe's nonce as read: the number of the transaction the owners sign. -/
  nonce : Nat
  /-- The hash the owners sign. -/
  hash : Nat
  /-- The owners who sign, each off chain or on chain, in ascending order of address. -/
  signers : List SafeSigner

/-- **In world `w` the Safe is ready to execute the transaction signed**, sent by `sender`.

1. It is a Safe 1.4.1 with no guard, running the code named.
2. Its nonce is the one the owners signed for.
3. The signers carry its threshold for the hash signed. -/
def SafeReadyIn (code : SafeCode) (w : World) (signing : SafeSigning) (sender : Address) : Prop :=
  IsPlainSafe code w signing.safe ∧ sload signing.safe w 5 = signing.nonce ∧
    SignersApprove w signing.safe sender signing.signers signing.hash

/-- **What is read of the Safe at the end of block `readAt`.** How it is settled: read, from the
Safe's code and storage by account proofs; the signatures made off chain by running the recovery.

1. The Safe is ready to execute the transaction signed.
2. No code is at address 1, so a call to it runs the signature recovery. -/
def SafeReadAtBlockEnd (code : SafeCode) (hist : History) (readAt : Nat) (signing : SafeSigning)
    (sender : Address) : Prop :=
  ∃ inHist : readAt < hist.runs.length,
    SafeReadyIn code (stateWorld hist.runs[readAt].post.state) signing sender ∧
      (hist.runs[readAt].post.state.getCode 1).size = 0

/-- **What is read at past blocks' ends, for a position a Safe owns.** How it is settled: read.

1. The two contracts are in place, and the position is held as `held` says, with liquidity, in a
   pool the statement covers (`ReadAtBlockEnds`).
2. The Safe is the position's owner.
3. The Safe is ready, and signature recovery is in place. -/
def ReadForSafe (code : SafeCode) (hist : History) (freshAt posmFreshAt readAt : Nat)
    (held : Holding) (signing : SafeSigning) (sender : Address) : Prop :=
  ReadAtBlockEnds hist freshAt posmFreshAt readAt held ∧ held.owner = signing.safe ∧
    SafeReadAtBlockEnd code hist readAt signing sender

/-- The gas figure for a withdrawal through a Safe: one number per fork for the whole transaction,
from whether the position has a subscriber, the gas each paying call is given, and the number of
signers. -/
abbrev SafeGasFigure : Type := Fork → Bool → Lp.PayGas → (signers : Nat) → Nat

/-- **The call depth a Safe's transaction leaves a payment**: the Safe's proxy and its singleton
use two more call levels than a transaction sent straight to the position manager (`payDepth`). -/
def safePayDepth : Nat := 1017

/-- **The transaction is sent to account `a`, with no value and `data` as its data.** -/
def SentTo (tx : Jaune.Transaction) (a : Address) (data : Bytes) : Prop :=
  tx.type.to? = some a ∧ tx.value = 0 ∧ tx.data = data

/-- **The Safe is sent the withdrawal as the block's next transaction.** How each part is settled:
chosen, except part 4.

1. The amount is at most the liquidity read.
2. The recipient fits (`RecipientFits`): it is neither contract, nor `1` or `2`, and if the
   request names it by the sender's alias, it is the Safe.
3. The hash the owners sign is the Safe's hash of the withdrawal request for the ask
   (`requestOf`), sent to the position manager, at the Safe's nonce as read, on the chain the
   block is on.
4. The block admits the transaction. Conduct, of whoever sends it and of whoever builds the block.
5. The landing block's timestamp is at most the deadline (`NotPastIn`). Read from its header;
   chosen.
6. It is a fee-market (EIP-1559) transaction.
7. It is sent to the Safe, with no value; its data is `execTransaction` with the position manager,
   the withdrawal request and the signers' signatures.
8. Its gas covers the gas figure. -/
def SendsToSafe (gasFigure : SafeGasFigure) {hist : History} (landing : BlockInProgress hist)
    (tx : Jaune.Transaction) (admitted : Transaction.Admitted) (signing : SafeSigning)
    (held : Holding) (ask : Ask) : Prop :=
  ask.amount ≤ held.liquidity ∧ RecipientFits held ask ∧
    signing.hash = safeTxHash landing.block.chainId.toNat signing.safe Posm.addr
      (requestOf held ask) signing.nonce ∧
    AdmittedNext landing tx admitted ∧ NotPastIn ask.deadline landing.block ∧ Lp.FeeMarket tx ∧
    SentTo tx signing.safe (execTransactionData Posm.addr
      (requestOf held ask) (safeSignatures signing.signers)) ∧
    gasFigure landing.block.fork held.subscribed ask.gas signing.signers.length ≤
      (allocateEvmGas landing.block.rules tx.gasLimit admitted.intrinsicGas).executionGas

/-- **Every call that runs as the Safe leaves it ready**, in what code did: if the Safe is ready
where the call starts, it is where the caller resumes. A call that fails changes nothing. -/
def KeepsSafeReady (code : SafeCode) (signing : SafeSigning) (sender : Address)
    (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    RunsAs signing.safe made.message.context = true →
    SafeReadyIn code made.start signing sender → SafeReadyIn code after signing sender

/-- **The Safe is kept ready from the reading up to the transaction.** Its storage changes only in
calls that run as the Safe, so this asks that none of them changes its singleton, guard, owners,
threshold or nonce, or withdraws an approval of the hash.

1. In every block after `readAt`.
2. In the block in progress, before the transaction. -/
def SafeKeptReady (code : SafeCode) (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (signing : SafeSigning) (sender : Address) : Prop :=
  (∀ blk ∈ hist.runs.drop (readAt + 1), KeepsSafeReady code signing sender (blockDid blk)) ∧
    KeepsSafeReady code signing sender (didSoFar landing)

/-- **The Safe's side leaves the position and the Safe as read, up to the transaction.** How it is
settled: conduct, of the Safe's owners, of any module they enabled, and of every other account
that may act on the position.

1. Nobody who may act on the position touches it (`LeftAloneBefore`): the Safe, an address it
   approved for the position, or an operator of the Safe. Owners who execute no other transaction
   of the Safe, with no module enabled, settle the Safe's own part of this and no more. An address
   the Safe approved earlier, or an operator it named earlier, is asked the same, and the owners
   cannot answer for it. (The comment here said until 2026-12-10 that such owners make the whole
   premise true alone; the second review, point 3, showed that wrong.) The form of this conduct
   that each account settles from what it sends is `OwnersSideSendsNothing`
   (`Headline/Conduct.lean`).
2. The Safe is kept ready (`SafeKeptReady`). Owners who execute no other transaction of the Safe,
   with no module enabled, make this part true alone. -/
def SafeSideConduct (code : SafeCode) (hist : History) (readAt : Nat)
    (landing : BlockInProgress hist) (held : Holding) (signing : SafeSigning) (sender : Address) :
    Prop :=
  LeftAloneBefore hist readAt landing held.t ∧ SafeKeptReady code hist readAt landing signing sender

/-- **The zero address sends the position manager nothing, and address 1 signs no delegation, from
the reading up to the transaction.** How it is settled: virtually certain. Nobody holds a key for
the zero address or for address 1 (a chance of `2^-160` per key), and no code is there to call
from.

1. No call reaches the position manager from the zero address (`NoCallFromZeroBefore`).
2. No delegation signed by address 1 is included in a block after `readAt`.
3. Nor ahead of the transaction in its block. So signature recovery stays in place. -/
def ZeroAndOneQuiet (hist : History) (readAt : Nat) (landing : BlockInProgress hist) : Prop :=
  NoCallFromZeroBefore hist readAt landing ∧
    (∀ blk ∈ hist.runs.drop (readAt + 1), NoDelegationBy 1 blk.body.transactions) ∧
    NoDelegationBy 1 landing.earlier

/-- **What is asked inside the transaction**, of each call to the position manager the holder `a`
makes in it. The calls are found in what the transaction tried, so this is asked also of a
withdrawal that would fail.

1. Inside it nobody who may act on the position touches it, and no call comes from the zero
   address (`UntouchedInside`). Conduct, and virtually certain.
2. Each currency of the pool behaves, at the call depth left to each payment. The token; for
   ether, virtually certain and, for a recipient that is a plain account as read at the block's
   end (`PlainRecipient`), read and conduct.
3. Where the removal starts, the principal meets the request's minima (`MinimaMet`). Chosen,
   against the market. -/
def BehavesInsideAsRead (books : RuleBooks) (hist : History) (freshAt readAt : Nat)
    (landing : BlockInProgress hist) (execution : TopLevel.Execution) (held : Holding) (ask : Ask)
    (depth : Nat) (a : Address) : Prop :=
  ∀ inner, RequestBy (ownCall execution) a inner →
    UntouchedInside held.t inner.made.attempt ∧
      CurrenciesBehave books hist freshAt landing inner held ask depth
        (PlainRecipient hist readAt landing ask.recipient) ∧
      MinimaMet held ask inner.made.attempt

/-- The number of a Safe's plain storage slots (slots 0 to 8: its singleton, the bases of its
modules and owners, the owner count, the threshold, the nonce, an unused word, and the bases of
its signed messages and approved hashes). -/
def safePlainSlots : Nat := 9

/-- **The storage words of the Safe that the check of a signer reads**, by the bytes hashed for
their slots: the signer's entry among the owners; for a signer on chain, also its approval of hash
`h`. -/
def SafeSigner.words (h : Nat) : SafeSigner → List Bytes
  | .approved owner => [mapPre (addrWord owner) 2, mapPre (addrWord owner) 8,
      mapPre (wordOf h) (hashSlot (mapPre (addrWord owner) 8) 0)]
  | .signed owner _ _ _ => [mapPre (addrWord owner) 2]

/-- **The hash premises of a withdrawal through a Safe.** How it is settled: virtually certain, as
in the withdrawal statement. Both are read over everything the transaction tried.

1. For the manager and the position manager: the hash premise for the position as read
   (`SlotsApartAsRead`).
2. For the Safe: what the code that runs as the Safe hashed in the history, in the block so far
   and in the transaction, with the words the check of each signer reads, are kept apart and clear
   of the Safe's plain slots (`AccountSlotsApart`). The Safe raises its nonce before it checks the
   signers. -/
def SafeSlotsApart (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (held : Holding) (signing : SafeSigning) : Prop :=
  SlotsApartAsRead hist readAt landing held (allTried execution) ∧
    AccountSlotsApart signing.safe safePlainSlots hist (didSoFar landing ++ [allTried execution])
      (signing.signers.flatMap (SafeSigner.words signing.hash))

/-- **The withdrawal is made through the holder's transaction.**

1. The transaction runs, and `execution` is its top-level call's run.
2. That call succeeds.
3. Among what it did and kept is a call to the position manager by the holder `a` in which the
   withdrawal is made (`WithdrawnIn`): the recipient is paid exactly what the position is owed
   where the removal starts, the position's liquidity is lower by exactly the amount, the fees owed
   count afresh, and it has no subscriber. -/
def WithdrawnThroughTx (books : RuleBooks) (held : Holding) (ask : Ask) {hist : History}
    (landing : BlockInProgress hist) (tx : Jaune.Transaction) (execution : TopLevel.Execution)
    (a : Address) : Prop :=
  Ran landing tx execution ∧ succeeded execution.settled = true ∧
    ∃ made inside after, Item.call made inside after ∈ everywhere [executionDid execution] ∧
      sentBy made = a ∧ Lp.RunsPosm made.message.context ∧
      WithdrawnIn books held ask made.result (.call made inside after)

/-- **Uniswap v4: a Safe that owns a position can withdraw.** The owners of a Safe (version 1.4.1,
no guard) that owns a position read the position and the Safe at the end of a block, and as many of
them as the Safe's threshold sign the withdrawal request for the position, an amount up to its
liquidity and a recipient. If the Safe's side leaves the position and the Safe as read from then
on, a transaction that carries `execTransaction` with the request and the signatures to the Safe,
wherever it lands in a later block, runs: the recipient is paid exactly what the position is owed
for that amount when the removal starts, the position's liquidity is lower by exactly the amount,
and the fees owed to it count afresh.

The statement, part by part, with how a reader standing at the end of a block settles each:

1. `UnderManagerForks`: every block of the history ran under one of the manager's forks. Read, for
   the blocks so far; for those to come it bounds when the withdrawal lands.
2. `ReadForSafe`: what is read: the two contracts fresh, the position at the end of block `readAt`,
   owned by the Safe, and the Safe ready there, with signature recovery in place. Read.
3. `SendsToSafe`: the Safe is sent the withdrawal as the next transaction of a block in progress.
   Chosen; that it is included is conduct, of whoever sends it and of whoever builds the block.
4. Then there is an `execution` of the transaction's top-level call (`IsRunAs`). The parts that
   follow are about it and what comes before it.
5. `SafeSideConduct`: the Safe's side leaves the position and the Safe as read. Conduct.
6. `ZeroAndOneQuiet`: nothing comes from the zero address, and address 1 signs no delegation.
   Virtually certain.
7. `BehavesInsideAsRead`: inside the Safe's call to the position manager nobody who may act on the
   position touches it, each currency of the pool behaves at the call depth a Safe's
   transaction leaves a payment (`safePayDepth`), and the principal meets the request's minima.
   Conduct; the token; for ether as in the withdrawal statement; the minima chosen, against the
   market.
8. `SafeSlotsApart`: the hash premises, for the position as read and for the Safe. Virtually
   certain.
9. `WithdrawnThroughTx`: the transaction succeeds, and the withdrawal is made in it.

Left out from the start: Safes of another version or with a guard; a signer that is a contract, or
that signs with `eth_sign`; a transaction of the Safe with any of its payment fields set; a
withdrawal a module makes; a Safe that is approved for the position but does not own it; and what
the withdrawal statement leaves out.

**Statement only**: `code` and `gasFigure` are parameters until the walks deliver them. -/
def v4_withdraws_through_safe (code : SafeCode) (gasFigure : SafeGasFigure) : Prop :=
  ∀ -- The chain so far, with whatever blocks come before the one the withdrawal lands in.
    (hist : History)
    -- Three blocks of it: the two at whose ends the manager and the position manager are read
    -- fresh, and the one at whose end the owners read the position and the Safe.
    (freshAt posmFreshAt readAt : Nat)
    -- What they read of the position there, and what they ask for.
    (held : Holding) (ask : Ask)
    -- The Safe, its nonce as read, the hash signed, and the owners who sign.
    (signing : SafeSigning)
    -- The block the withdrawal lands in, as far as it has run when the withdrawal's turn comes.
    (landing : BlockInProgress hist)
    -- The transaction to the Safe, and what the block's admission of it records (its sender, its
    -- gas).
    (tx : Jaune.Transaction) (admitted : Transaction.Admitted),
    UnderManagerForks hist →
    ReadForSafe code hist freshAt posmFreshAt readAt held signing admitted.sender →
    SendsToSafe gasFigure landing tx admitted signing held ask →
    -- The execution of the transaction's call: everything it did, from start to finish.
    ∃ execution, IsRunAs landing tx admitted execution ∧
      -- For any rule books for the pool's two currencies:
      ∀ books : RuleBooks,
        SafeSideConduct code hist readAt landing held signing admitted.sender →
        ZeroAndOneQuiet hist readAt landing →
        BehavesInsideAsRead books hist freshAt readAt landing execution held ask safePayDepth
          signing.safe →
        SafeSlotsApart hist readAt landing execution held signing →
        WithdrawnThroughTx books held ask landing tx execution signing.safe

/-! ## 3. Through `ALMProxy`, for a call -/

/-- **What is asked of others inside the holder's call**, for each call to the position manager
the holder `a` makes in it: the call statement's premises.

1. What that call tried is as asked (`TriedAsAsked`): inside it the position is kept as read where
   it starts, and no permit for it is accepted (`KeptAsReadInside`; conduct); no call comes from
   the zero address (virtually certain); and the principal meets the request's minima (chosen,
   against the market).
2. Each currency of the pool behaves. The token; for ether, virtually certain and the recipient.
3. The hash premises (`CallSlotsApart`): for the position where that call starts, and for whoever
   calls the position manager inside it. Virtually certain. -/
def BehavesInside (books : RuleBooks) (hist : History) (freshAt : Nat)
    (landing : BlockInProgress hist) (execution : TopLevel.Execution) (held : Holding) (ask : Ask)
    (depth : Nat) (outer : CallTried) (a : Address) : Prop :=
  ∀ inner, RequestBy outer a inner →
    TriedAsAsked held ask inner.made ∧
    CurrenciesBehave books hist freshAt landing inner held ask depth
      (PlainAt inner.made.call.start ask.recipient) ∧
    CallSlotsApart hist landing execution held inner.made

/-- **The withdrawal is made through the holder's call.**

1. The holder's call succeeds.
2. Among what it did and kept when it returned (`CallMade.kept`) is a call to the position manager
   by the holder `a` in which the withdrawal is made (`WithdrawnIn`): the recipient is paid exactly
   what the position is owed where the removal starts, the position's liquidity is lower by
   exactly the amount, the fees owed count afresh, and it has no subscriber.

It reads what was kept, as `WithdrawnThroughTx` does for a transaction: a call that sits under a
call that failed is not among what the holder's call kept, so a withdrawal that was undone is not
a witness. Whether the transaction keeps the holder's call is the caller's part. -/
def WithdrawnThrough (books : RuleBooks) (held : Holding) (ask : Ask) (outer : CallTried)
    (a : Address) : Prop :=
  succeeded outer.made.call.result = true ∧
    ∃ made inside after, Item.call made inside after ∈ everywhere [outer.made.kept] ∧
      sentBy made = a ∧ Lp.RunsPosm made.message.context ∧
      WithdrawnIn books held ask made.result (.call made inside after)

/-- `ALMProxy`'s address on mainnet. -/
def almProxy : Address := 0x1601843c5e9bc251a3272907010afa41fa18347e

/-- `doCall(address,bytes)`. -/
def selDoCall : Nat := selector "doCall(address,bytes)"

/-- **The call `doCall(target, data)`.** -/
def doCallData (target : Address) (data : Bytes) : Bytes :=
  (wordOf selDoCall).drop 28 ++ addrWord target ++ wordOf 64 ++ Lp.abiBytes data

/-- The proxy's controller role: `keccak256("CONTROLLER")`, which `CONTROLLER()` returns on chain. -/
def almControllerRole : Nat := keccakN (asciiBytes "CONTROLLER")

/-- **Account `a` has the proxy's `CONTROLLER` role in world `w`** (`hasRole(CONTROLLER, a)`): the
roles are the mapping at slot 0, as OpenZeppelin's `AccessControl` lays them out (checked against
the present holder's word on chain). -/
def HasControllerRole (w : World) (a : Address) : Prop :=
  bits (sload almProxy w
    (hashSlot (mapPre (addrWord a) (hashSlot (mapPre (wordOf almControllerRole) 0) 0)) 0)) 0 8 ≠ 0

/-- **The call asks `ALMProxy` to forward the withdrawal request.** Chosen, by the controller.

1. It is a plain call to `ALMProxy`.
2. `ALMProxy`'s code is what runs.
3. Its data is `doCall` with the position manager and the withdrawal request for the position and
   the ask (`requestOf`).
4. The ask's deadline has not passed (`NotPast`): the controller read names the block's own
   timestamp.
5. It is given at least the gas figure.
6. It leaves each paying call at least `depth` call levels: the proxy uses one more than a call
   straight to the position manager.
7. The ask fits the position as read. -/
def AsksAlmProxy (code : ByteArray) (gasFigure : Lp.GasFigure) (held : Holding) (ask : Ask)
    (depth : Nat) (made : Call) : Prop :=
  IsPlainCallTo made almProxy ∧ made.message.context.code = code ∧
    made.message.context.calldata = doCallData Posm.addr (requestOf held ask) ∧
    NotPast ask.deadline made ∧
    gasFigure made.message.context.block.fork made.start held ask ≤ made.message.gas ∧
    depth + 6 ≤ made.message.context.depthLeft ∧ AskFits held ask

/-- **Uniswap v4: a withdrawal through `ALMProxy` succeeds.** A call of `ALMProxy.doCall` by an
account with the `CONTROLLER` role, forwarding the withdrawal request for a position `ALMProxy`
owns, made where no frame of the manager is in progress, succeeds, and the withdrawal is made in
it and kept by it.

It is a statement for a call, and an enabling one: the accounts that hold the role are contracts,
so its premises about the world where the call starts (parts 5 and 6) are for a theorem about the
controller's code, which is not read.

The statement, part by part, with how each is settled:

1. `UnderManagerForks`. Read.
2. `ContractsInPlace`. Read.
3. `TriedInNext`: `c` is a call tried in the next transaction of a block in progress.
4. `AsksAlmProxy`: the call asks `ALMProxy` to forward the request for the ask, whose deadline has
   not passed. Chosen, by the controller.
5. `HasControllerRole`: where the call starts its sender has the role. The caller.
6. `ReadyAt`: where the call starts the position is as read, `ALMProxy` owns it, both contracts
   are at rest, and no frame of the manager is in progress. The caller.
7. `BehavesInside`: what is asked of others inside the call, of each call to the position manager
   that `ALMProxy` tried in it: the call statement's premises, with its conduct
   (`KeptAsReadInside`).
8. `WithdrawnThrough`: the call succeeds, and among what it kept is a call by `ALMProxy` to the
   position manager in which the withdrawal is made.

**Statement only**: `code` (the proxy's runtime) and `gasFigure` are parameters until the walks
deliver them. -/
def v4_withdraws_through_alm_proxy (code : ByteArray) (gasFigure : Lp.GasFigure) : Prop :=
  ∀ -- The chain so far, and the two blocks at whose ends the manager and the position manager
    -- are read fresh.
    (hist : History) (freshAt posmFreshAt : Nat)
    -- The position as read where the call starts, what is asked for (with the request's deadline,
    -- minima and recipient word), and the call depth left to each paying call.
    (held : Holding) (ask : Ask) (depth : Nat)
    -- The block in progress, its next transaction, and the run of that transaction's call.
    (landing : BlockInProgress hist) (tx : Jaune.Transaction) (admitted : Transaction.Admitted)
    (execution : TopLevel.Execution)
    -- The call to `ALMProxy`, with what the transaction had done before it.
    (c : CallTried),
    UnderManagerForks hist → ContractsInPlace hist freshAt posmFreshAt →
    TriedInNext landing tx admitted execution c →
    AsksAlmProxy code gasFigure held ask depth c.made.call →
    HasControllerRole c.made.call.start (sentBy c.made.call) →
    ReadyAt c held almProxy →
    -- For any rule books for the pool's two currencies:
    ∀ books : RuleBooks,
      BehavesInside books hist freshAt landing execution held ask depth c almProxy →
      WithdrawnThrough books held ask c almProxy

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

#assert_surface_clean Blanc.V4.Headline.v4_withdraws_through_safe
#assurance_surface Blanc.V4.Headline.v4_withdraws_through_safe
#assert_surface_clean Blanc.V4.Headline.v4_withdraws_through_alm_proxy

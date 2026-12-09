import Blanc.Uniswap.V4.Headline.Withdrawal

/-!
# Uniswap v4 integrity for a liquidity provider: nothing else touches a position (a first draft)

Two statements, both **statements only**, drafted on 2026-12-10 for the user's review. Neither is
approved and neither is proved.

## What they say

* `v4_position_untouched_headline`. The owner of a position reads it at the end of a block. If no
  account that may act on the position touches it in the blocks after, then at the end of every
  later block the position is exactly as it was read: the same owner, the same pool and range, the
  same liquidity, fees counted from the same point, and the same subscriber. Nobody else can move
  it, shrink it, collect its fees, or re-point it.
* `v4_no_new_actor_headline`. Take an account that may not act on the position at that block's
  end. If the accounts that may act on it do not let that account in, and the position manager
  accepts no signature by the owner, then at the end of every later block that account still may
  not act on it. So the set of accounts the first statement's premise is about grows only by what
  the owner's side does, or by a permit the owner signed.

Together they are the goal's second integrity clause, in the user's words of 2026-11-27: "when I
did *NOT* make a legitimate liquidity-changing move, my liquidity does not change."

## How they are laid out

As the withdrawal statement is, for a reader who stands at the end of a block. Each premise's
comment says how such a reader settles it: **read**, **conduct**, or **virtually certain**.

The moments are the ends of blocks. A world inside a block is not spoken of: the withdrawal
statement's own step from a block's end to the start of a transaction is for its proof.

## What is not here

* **The first clause**, "a move does what it asks", for moves that add liquidity (a minting, an
  increase). A decrease is covered by the withdrawal statement. An addition is paid for through a
  contract that is not in the tree (Permit2), and what the mover is charged is read from the
  manager's answer to the position manager; neither has vocabulary yet. Not drafted.
* **Operators as a set.** The second statement is about one account at a time, because the hash
  premise lists the storage words it reads and an operator's word depends on the account.

## Owed by the proof, and a risk

That a position's pool and range are never rewritten needs the pool's key, once filed under the
first 25 bytes of its id, to stay as filed. The position manager rewrites a filed key only while
its tick spacing reads zero. That a position that exists has a filed key with a tick spacing that
is not zero follows from how the position manager mints, from its storage as deployed. If the
proof needs that storage read at a block's end (an account proof at block 21,689,089, already
verified), a premise like the manager's `FreshAtBlockEnd` joins part 2 of both statements.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-! ## 1. A position's record -/

/-- **`w` is the world at the end of block `n`.** Anyone can read a position there and check the
reading by account proofs of the two contracts' storage against the block's state root. -/
def AtBlockEnd (hist : History) (n : Nat) (w : World) : Prop :=
  ∃ inHist : n < hist.runs.length, w = stateWorld hist.runs[n].post.state

/-- **Position `t` is the same in two worlds.**

1. The same owner.
2. The same pool and range.
3. The same liquidity.
4. Fees counted from the same point, on each side: the position's fee snapshot.
5. A subscriber in both or in neither.
6. The same subscriber. -/
def SamePosition (t : U256) (before after : World) : Prop :=
  Lp.owner after t = Lp.owner before t ∧ Lp.position after t = Lp.position before t ∧
    Lp.liquidity after t = Lp.liquidity before t ∧
    (∀ i, positionLast after (Lp.position after t) i = positionLast before (Lp.position before t) i) ∧
    Lp.hasSubscriber after t = Lp.hasSubscriber before t ∧
    Lp.subscriber after t = Lp.subscriber before t

/-! ## 2. What is read -/

/-- **The two contracts are in place.** How it is settled: read, once each, by an account proof at
a block's end (done for blocks 21,688,329 and 21,689,089; Plans
`evidence/blanc-uniswap-line-v1/account-proof-20261203/`).

1. At the end of block `freshAt` the manager is fresh: its code is the certified runtime and every
   storage slot but its owner's is zero.
2. At the end of some block the position manager's code is the certified runtime. -/
def ContractsInPlace (hist : History) (freshAt : Nat) : Prop :=
  FreshAtBlockEnd hist freshAt ∧ ∃ j, PosmPlacedAtBlockEnd hist j

/-- **At the end of block `readAt` the position exists, in world `w`.** How it is settled: read. -/
def ExistsAtBlockEnd (hist : History) (readAt : Nat) (t : U256) (w : World) : Prop :=
  AtBlockEnd hist readAt w ∧ Lp.owner w t ≠ 0

/-! ## 3. The conduct asked, and what is virtually certain -/

/-- **No account that may act on position `t` touches it**, in what code did: every call to the
position manager sent by an account that may act on `t` when the call starts (its owner, the
address approved for it, an operator of its owner) leaves `t` the same (`SamePosition`), from the
world the call starts in to the world its caller resumes in.

Calls by anyone else are not mentioned: that they cannot change the position is the statement. -/
def LeftUntouched (t : U256) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    Lp.RunsPosm made.message.context → Lp.ApprovedOrOwner made.start (sentBy made) t →
    SamePosition t made.start after

/-- **No call reaches the position manager from the zero address.** The position manager's own
check lets a caller at the zero address act on any position with no approved address, because
"no approved address" is stored as zero. -/
def NoCallFromZero (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    Lp.RunsPosm made.message.context → sentBy made ≠ 0

/-- **After block `readAt`, no account that may act on position `t` touches it, and none calls from
the zero address.**

1. In every block after `readAt`, no account that may act on `t` touches it. Conduct, of the owner
   and of the accounts let in by the owner's side; `v4_no_new_actor_headline` says nobody else is
   among them.
2. In every block after `readAt`, no call reaches the position manager from the zero address.
   Virtually certain: nobody holds a key for the zero address (a chance of `2^-160` per key), and
   no code is there to call from it. -/
def UntouchedAfter (hist : History) (readAt : Nat) (t : U256) : Prop :=
  (∀ blk ∈ hist.runs.drop (readAt + 1), LeftUntouched t (blockDid blk)) ∧
    ∀ blk ∈ hist.runs.drop (readAt + 1), NoCallFromZero (blockDid blk)

/-- **The hash premise of a position**: for the manager and for the position manager, what it
hashed in the history, the storage words that hold position `t` as read in `w` (with the operator
word of account `a`), and its constants are kept apart: more than 8 slots from each other, clear of
the plain slots, and clear of the top of the slot space. It is the withdrawal statement's hash
premise with no transaction. -/
def PositionSlotsApart (hist : History) (w : World) (t : U256) (a : Address) : Prop :=
  WithdrawalSlotsApart hist w t a []

/-! ## 4. Nothing else touches a position -/

/-- **Uniswap v4: nobody else can touch a position.** The owner of a position reads it at the end
of a block. If no account that may act on it touches it in the blocks after, then at the end of
every later block it is exactly as read: the same owner, pool, range and liquidity, fees counted
from the same point, and the same subscriber.

The statement, part by part, with how a reader standing at the end of a block settles each:

1. `UnderManagerForks`: every block of the history ran under one of the forks the manager has run
   under since it was deployed. Read, for the blocks so far; for those to come it bounds how far
   ahead the statement speaks.
2. `ContractsInPlace`: the two contracts are in place. Read.
3. `ExistsAtBlockEnd`: at the end of block `readAt` the position exists. Read.
4. `UntouchedAfter`: afterwards no account that may act on it touches it, and none calls from the
   zero address. Conduct, and virtually certain.
5. `PositionSlotsApart`: the hash premise. Virtually certain, as in the withdrawal statement.
6. Then at the end of every later block the position is the same (`SamePosition`).

So a position changes only if an account that may act on it changes it; two hashes land within 8
slots of each other; a call comes from the zero address; or the chain has moved to a fork not on
the list.

What it does not say: that the fees owed stay the same. They grow as the pool trades; the fee
statement (`v4_fees_owed_headline`) says by how much. Here they are counted from the same point.

**Statement only.** -/
def v4_position_untouched_headline : Prop :=
  ∀ -- The chain so far, with whatever blocks come after the reading.
    (hist : History)
    -- Two blocks of it: the one at whose end the manager is read fresh, and the one at whose end
    -- the owner reads the position.
    (freshAt readAt : Nat)
    -- The position, and the world it is read in.
    (t : U256) (read : World),
    UnderManagerForks hist → ContractsInPlace hist freshAt →
    ExistsAtBlockEnd hist readAt t read →
    UntouchedAfter hist readAt t →
    PositionSlotsApart hist read t (Lp.owner read t) →
    -- A later block, and the world at its end.
    ∀ (later : Nat) (then_ : World), readAt ≤ later → AtBlockEnd hist later then_ →
      SamePosition t read then_

/-! ## 5. Nobody new may act on a position -/

/-- **The position manager's code made the call.** -/
def ByPosmCode (made : Call) : Prop := ∃ ctx, made.caller = some ctx ∧ Lp.RunsPosm ctx

/-- The first four bytes of a contract's reply that says a signature is good (ERC-1271). -/
def signatureGoodReply : Bytes := [0x16, 0x26, 0xba, 0x7e]

/-- **In this call the position manager found a signature by `signer` good.** It checks a
signature in one of two ways, and each shows as a call it makes: to the signature-recovery
precompile (address `1`), which answers with the signer's address; or, for a signer that has code,
to the signer itself, which answers that the signature is good. -/
def AcceptsSignatureBy (signer : Address) (made : Call) : Prop :=
  ByPosmCode made ∧ ∃ out gl sg w' sub tr, made.result = .ok (.success out gl sg w' sub tr) ∧
    ((made.message.context.recipient = 1 ∧ out = addrWord signer) ∨
      (made.message.context.recipient = signer ∧ out.take 4 = signatureGoodReply))

/-- **The position manager accepts no signature by `signer`**, in what code did. -/
def NoSignatureAccepted (signer : Address) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items → ¬ AcceptsSignatureBy signer made

/-- **No account that may act on position `t` lets `a` in or hands the position on**, in what code
did: every call to the position manager sent by an account that may act on `t` when the call
starts leaves `t` with the same owner and `a` still unable to act on it. -/
def NotLetIn (t : U256) (a : Address) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    Lp.RunsPosm made.message.context → Lp.ApprovedOrOwner made.start (sentBy made) t →
    Lp.owner after t = Lp.owner made.start t ∧ ¬ Lp.ApprovedOrOwner after a t

/-- **After block `readAt`, account `a` is not let in to position `t`.**

1. In every block after `readAt`, no account that may act on `t` lets `a` in or hands the position
   on. Conduct, of the owner's side.
2. In every block after `readAt`, the position manager accepts no signature by the owner. Conduct,
   of whoever holds the owner's key: sign no permit. For an owner that has signed one, the
   statement does not speak. (That nobody else can produce such a signature is virtually certain.)
3. In every block after `readAt`, no call reaches the position manager from the zero address.
   Virtually certain. -/
def NotLetInAfter (hist : History) (readAt : Nat) (t : U256) (owner a : Address) : Prop :=
  (∀ blk ∈ hist.runs.drop (readAt + 1), NotLetIn t a (blockDid blk)) ∧
    (∀ blk ∈ hist.runs.drop (readAt + 1), NoSignatureAccepted owner (blockDid blk)) ∧
    ∀ blk ∈ hist.runs.drop (readAt + 1), NoCallFromZero (blockDid blk)

/-- **Uniswap v4: nobody new may act on a position unless its owner's side lets them.** Take an
account that may not act on a position at the end of a block. If no account that may act on the
position lets it in or hands the position on, and the position manager accepts no signature by the
owner, then at the end of every later block that account still may not act on the position.

The statement, part by part, with how a reader standing at the end of a block settles each:

1. `UnderManagerForks`. Read, as above.
2. `ContractsInPlace`. Read.
3. `ExistsAtBlockEnd`: at the end of block `readAt` the position exists. Read.
4. At that block's end, `a` may not act on it. Read: `a` is not its owner, not the address approved
   for it, and not an operator of its owner (`ownerOf`, `getApproved`, `isApprovedForAll`).
5. `NotLetInAfter`: afterwards `a` is not let in. Conduct, and virtually certain.
6. `PositionSlotsApart`: the hash premise. Virtually certain.
7. Then at the end of every later block `a` may not act on the position.

**Statement only.** -/
def v4_no_new_actor_headline : Prop :=
  ∀ -- The chain so far, with whatever blocks come after the reading.
    (hist : History)
    -- Two blocks of it: the one at whose end the manager is read fresh, and the one at whose end
    -- the owner reads the position.
    (freshAt readAt : Nat)
    -- The position, the world it is read in, and an account.
    (t : U256) (read : World) (a : Address),
    UnderManagerForks hist → ContractsInPlace hist freshAt →
    ExistsAtBlockEnd hist readAt t read → ¬ Lp.ApprovedOrOwner read a t →
    NotLetInAfter hist readAt t (Lp.owner read t) a →
    PositionSlotsApart hist read t a →
    -- A later block, and the world at its end.
    ∀ (later : Nat) (then_ : World), readAt ≤ later → AtBlockEnd hist later then_ →
      ¬ Lp.ApprovedOrOwner then_ a t

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_position_untouched_headline
#assurance_surface Blanc.V4.Headline.v4_position_untouched_headline
#assert_surface_clean Blanc.V4.Headline.v4_no_new_actor_headline
#assurance_surface Blanc.V4.Headline.v4_no_new_actor_headline

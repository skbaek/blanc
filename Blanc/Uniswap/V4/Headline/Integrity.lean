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
  accepts no signature by the owner, then that account still may not act on it at the end of every
  later block and where every call of a later block starts. So the set of accounts the first
  statement's premise is about grows only by what the owner's side does, or by a permit the owner
  signed.

Together they are the goal's second integrity clause, in the user's words of 2026-11-27: "when I
did *NOT* make a legitimate liquidity-changing move, my liquidity does not change."

## How they are laid out

As the withdrawal statement is, for a reader who stands at the end of a block. Each premise's
comment says how such a reader settles it: **read**, **conduct**, or **virtually certain**.

## Where each conclusion is read

* **The second statement is read wherever a call of a later block starts**, and at later blocks'
  ends (`SeenAfter`). The conduct premises of the first statement and of the withdrawal statement
  ask something of each call to the position manager by an account that may act on the position
  *where that call starts*. So this is the form that lets a reader set aside the calls of an
  account that was never let in.
* **The first statement is read at later blocks' ends only.** Inside a call by an account that may
  act on the position, the position can differ from the reading and be put back before the call
  returns (a decrease and an increase in one request); the conduct premise speaks of the call as a
  whole.

## What the second statement does not need

It is about who may act on a position, which only the position manager's storage says. So it asks
nothing of the manager: the position manager is read fresh, and the hash premise lists the
position manager's words alone.

## What is not here

* **The first clause**, "a move does what it asks", for moves that add liquidity (a minting, an
  increase). A decrease is covered by the withdrawal statement. Not drafted. The goal keeps the
  payment for an addition (the position manager's settling code and Permit2) out of this clause
  (goal section 2), so nothing about Permit2 is needed to state it: it would say that the move
  changes the position's liquidity by exactly the amount asked, and that the pool charges the
  position manager for it within the maxima the move named. Whether to draft it is open
  (`Headline/README.md`).
* **Operators as a set.** The second statement is about one account at a time, because the hash
  premise lists the storage words it reads and an operator's word depends on the account. A reader
  cannot read that word for every account, so it does not by itself give "only these accounts may
  act"; how to state that is to be settled when the statement's derivation is written.

## Why the position manager is read fresh

That a position's pool and range are never rewritten needs the pool's key, once filed under the
first 25 bytes of its id, to stay as filed. The position manager rewrites a filed key only while
its tick spacing reads zero, and a position that exists has a filed key whose tick spacing is not
zero because of how the position manager mints, from its storage as deployed. In a history that
starts from other storage, a stranger's mint can overwrite the key. So both statements take the
position manager fresh at a block's end, no later than the reading (an account proof at block
21,689,089, verified).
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
    (∀ side : Side, positionLast after (Lp.position after t) side.idx =
      positionLast before (Lp.position before t) side.idx) ∧
    Lp.hasSubscriber after t = Lp.hasSubscriber before t ∧
    Lp.subscriber after t = Lp.subscriber before t

/-! ## 2. What is read -/

/-- **At the end of block `readAt` the position exists, in world `w`.** How it is settled: read. -/
def ExistsAtBlockEnd (hist : History) (readAt : Nat) (t : U256) (w : World) : Prop :=
  AtBlockEnd hist readAt w ∧ Lp.owner w t ≠ 0

/-- **The position manager is in place by the end of block `readAt`**: it is fresh at the end of
block `posmFreshAt`, which is no later than `readAt`. How it is settled: read, once, by an account
proof at the end of the block the position manager was deployed in (done for block 21,689,089). -/
def PosmInPlaceBy (hist : History) (posmFreshAt readAt : Nat) : Prop :=
  PosmFreshAtBlockEnd hist posmFreshAt ∧ posmFreshAt ≤ readAt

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
2. `ContractsInPlaceBy`: the two contracts are in place by the end of block `readAt`: each is read
   fresh at a block no later than it. Read.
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
    -- Three blocks of it: the two at whose ends the manager and the position manager are read
    -- fresh, and the one at whose end the owner reads the position.
    (freshAt posmFreshAt readAt : Nat)
    -- The position, and the world it is read in.
    (t : U256) (read : World),
    UnderManagerForks hist → ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    ExistsAtBlockEnd hist readAt t read →
    UntouchedAfter hist readAt t →
    PositionSlotsApart hist read t (Lp.owner read t) →
    -- A later block, and the world at its end.
    ∀ (later : Nat) (atEnd : World), readAt ≤ later → AtBlockEnd hist later atEnd →
      SamePosition t read atEnd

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

/-- **A world seen after block `readAt`**: the end of block `readAt` or of a later block; or the
world in which a call made in a later block starts, wherever the call is nested and whether or not
it succeeded. The second is where the conduct premises ask who may act on a position. -/
inductive SeenAfter (hist : History) (readAt : Nat) : World → Prop
  /-- The end of block `later`, which is `readAt` or after it. -/
  | blockEnd (later : Nat) (notBefore : readAt ≤ later) (inHist : later < hist.runs.length) :
      SeenAfter hist readAt (stateWorld hist.runs[later].post.state)
  /-- Where a call starts, among what block `later`, which is after `readAt`, did. -/
  | callStart (later : Nat) (isLater : readAt < later) (inHist : later < hist.runs.length)
      (made : Call) (inside : List Item) (after : World)
      (inBlock : Item.call made inside after ∈ everywhere (blockDid hist.runs[later])) :
      SeenAfter hist readAt made.start

/-- **Uniswap v4: nobody new may act on a position unless its owner's side lets them.** Take an
account that may not act on a position at the end of a block. If no account that may act on the
position lets it in or hands the position on, and the position manager accepts no signature by the
owner, then that account still may not act on the position at the end of every later block, and
where every call of a later block starts.

The statement, part by part, with how a reader standing at the end of a block settles each:

1. `UnderManagerForks`. Read, as above.
2. `PosmInPlaceBy`: the position manager is in place by the end of block `readAt`. Read. Nothing
   is asked of the manager.
3. `ExistsAtBlockEnd`: at the end of block `readAt` the position exists. Read.
4. At that block's end, `a` may not act on it. Read: `a` is not its owner, not the address approved
   for it, and not an operator of its owner (`ownerOf`, `getApproved`, `isApprovedForAll`).
5. `NotLetInAfter`: afterwards `a` is not let in. Conduct, and virtually certain.
6. `PosmSlotsApart`: the hash premise, for the position manager's storage alone. Virtually certain.
7. Then in every world seen afterwards (`SeenAfter`), `a` may not act on the position.

**Statement only.** -/
def v4_no_new_actor_headline : Prop :=
  ∀ -- The chain so far, with whatever blocks come after the reading.
    (hist : History)
    -- Two blocks of it: the one at whose end the position manager is read fresh, and the one at
    -- whose end the owner reads the position.
    (posmFreshAt readAt : Nat)
    -- The position, the world it is read in, and an account.
    (t : U256) (read : World) (a : Address),
    UnderManagerForks hist → PosmInPlaceBy hist posmFreshAt readAt →
    ExistsAtBlockEnd hist readAt t read → ¬ Lp.ApprovedOrOwner read a t →
    NotLetInAfter hist readAt t (Lp.owner read t) a →
    PosmSlotsApart hist read t a [] →
    -- A world seen afterwards: a later block's end, or where a call of a later block starts.
    ∀ seen : World, SeenAfter hist readAt seen → ¬ Lp.ApprovedOrOwner seen a t

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_position_untouched_headline
#assurance_surface Blanc.V4.Headline.v4_position_untouched_headline
#assert_surface_clean Blanc.V4.Headline.v4_no_new_actor_headline
#assurance_surface Blanc.V4.Headline.v4_no_new_actor_headline

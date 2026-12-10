import Blanc.Uniswap.V4.Headline.Withdrawal

/-!
# Uniswap v4 integrity for a liquidity provider: a position stays as it is, and closed

`v4_position_kept_headline`, in section 5, is a **statement only**, drafted on 2026-12-10. The
user chose it that day in place of the two statements first drafted (the last paragraph of
"Choices to judge"). Its text awaits the user's review, and it is not proved. Its conduct premise
was repaired the same day ("The repair of the conduct premise", below).

## What it says

The owner of a position reads it at the end of a block. If the accounts that may act on the
position then leave it alone and let nobody in, not even for the length of one of their calls, and
the owner signs no permit, then:

* at the end of every later block the position is exactly as it was read: the same owner, the
  same pool and range, the same liquidity, fees counted from the same point, and the same
  subscriber; and
* nobody may act on it who could not at the reading, at the end of every later block and where
  every call of a later block starts.

So nobody else can move it, shrink it, collect its fees, re-point it, or come to act on it.

It is the goal's second integrity clause, in the user's words of 2026-11-27: "when I did *NOT*
make a legitimate liquidity-changing move, my liquidity does not change."

## The repair of the conduct premise (2026-12-10)

As first drafted, the conduct premise (`KeptBy`) asked two things of each call to the position
manager by an account that may act at the reading, both about the call's two ends: the position is
the same when the call returns, and nobody may act on it then who could not when the call started.
The second conclusion is read wherever a later call starts, and so also inside such a call. There
it was false. The owner calls `safeTransferFrom` to a contract that sends the position back before
it answers. The owner's call ends as it started, yet inside it the contract owns the position.
This was shown by execution on the deployed code (`Exec/WitnessIntegrity.lean`).

The repair the user took (second review, points 2 and 3; repair (b) of the decision packet): the
conduct premise also covers the calls nested in such a call. Wherever a call made inside it
starts, whoever may act on the position could where the outer call started (`KeptBy`, part 3). On
the trace that showed the defect this part fails, at the three calls the receiving contract is
part of.

The premise is still phrased by what the calls do. The premise about what the owner's side sends,
which gives it, is in `Headline/Conduct.lean`, with the lemma that carries this statement to the
withdrawal statement's conduct premises.

## Choices to judge

* **Conduct is asked of the accounts that may act on the position at the reading**: a set fixed
  by one world, in which any account's membership is three reads (`ownerOf`, `getApproved`,
  `isApprovedForAll`). So an owner at a block's end can say whose conduct she is asking for. The
  derivation is in the goal store, `reports/v4-integrity-situated-test-20261210.md`.
* **The price is a second hash premise** (`CallersSlotsApart`): for each account that calls the
  position manager afterwards, the word that would make that account an operator is kept apart
  from every other slot.
* **The owner signs no permit** (`NoSignatureAccepted`): in the blocks after the reading the
  position manager accepts no signature by the owner. For an owner that has signed one, the
  statement does not speak.
* **The first conclusion is read at later blocks' ends only.** Inside a call by an account that
  may act on the position, the position can differ from the reading and be put back before the
  call returns (a decrease and an increase in one request); the conduct premise speaks of the
  call as a whole.
* **The second conclusion is also read wherever a call of a later block starts** (`SeenAfter`).
  The withdrawal statement's conduct premise asks something of each call to the position manager
  by an account that may act on the position *where that call starts*. So this is the form that
  lets a reader set aside the calls of an account that was never let in.
* **The second conclusion speaks of one account at a time**, with that account's operator word
  kept apart (`PosmSlotsApart`), as the hash premise for the callers does.
* **It is laid out as the withdrawal statement is**, for a reader who stands at the end of a
  block. Each premise's comment says how such a reader settles it: **read**, **conduct**, or
  **virtually certain**.

The two statements it replaced, `v4_position_untouched_headline` and `v4_no_new_actor_headline`,
were drafted the same day and gave the two conclusions separately. They asked conduct of whoever
may act on the position *when each call starts*. Who that is depends on everything that happened
before the call, so an owner at a block's end could not say whose conduct she was asking for, and
the two could not be put together without an induction over time that neither gave. They needed
no hash premise for the callers.

## What is not here

* **The first clause**, "a move does what it asks", for moves that add liquidity (a minting, an
  increase). A decrease is covered by the withdrawal statement. Not drafted. The goal keeps the
  payment for an addition (the position manager's settling code and Permit2) out of this clause
  (goal section 2), so nothing about Permit2 is needed to state it: it would say that the move
  changes the position's liquidity by exactly the amount asked, and that the pool charges the
  position manager for it within the maxima the move named. Whether to draft it is open
  (`Headline/README.md`).
* **Operators as a list.** Whether one account is an operator of the owner is one read. That no
  account other than those a reader knows of is one is not: the operators are a mapping, and no
  single read shows it empty. The statement does not need the list, because it asks conduct of
  whoever may act at the reading. An owner who wants to say "that is only me" needs a fact about
  the past: an owner's operators come only from the owner's own `setApprovalForAll` calls and
  from signatures by the owner that the position manager accepted. That statement is not drafted.
* **The step to the withdrawal statement** is stated in `Headline/Conduct.lean`
  (`v4_kept_gives_left_alone`). This statement speaks of the blocks after the reading. The
  withdrawal statement's conduct premise (`LeftAloneThroughout`) also covers the block in progress
  and the inside of the withdrawal, and it asks conduct of whoever may act on the position when
  each call starts. The lemma there takes this statement's premises over that span and concludes
  the withdrawal's two conduct premises exactly.

## Why the position manager is read fresh

That a position's pool and range are never rewritten needs the pool's key, once filed under the
first 25 bytes of its id, to stay as filed. The position manager rewrites a filed key only while
its tick spacing reads zero, and a position that exists has a filed key whose tick spacing is not
zero because of how the position manager mints, from its storage as deployed. In a history that
starts from other storage, a stranger's mint can overwrite the key. So the statement takes the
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

/-! ## 3. The conduct asked, and what is virtually certain -/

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

/-- **The accounts that may act on position `t` at the reading leave it alone and let nobody in**,
in what code did: every call to the position manager sent by an account that may act on `t` in
world `read` (its owner there, the address approved for it there, an operator of its owner there)

1. leaves `t` the same (`SamePosition`), from the world the call starts in to the world its caller
   resumes in,
2. lets nobody in: whoever may act on `t` when its caller resumes could when the call started, and
3. lets nobody in for the length of the call either: wherever a call made inside it starts,
   however deep, whoever may act on `t` there could when the call started. (Added on 2026-12-10.
   Without it an owner could hand the position to a contract that hands it back before the
   owner's call returns, and the contract could act on it in between.)

Calls by anyone else are not mentioned: that they can do none of this is the statement. An
account that sends the position manager nothing makes this true of itself.

It is phrased by what the calls do. `OwnersSideSendsNothing` (`Headline/Conduct.lean`) is the
premise about what the accounts send, and is stated to give this one. -/
def KeptBy (read : World) (t : U256) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    Lp.RunsPosm made.message.context → Lp.ApprovedOrOwner read (sentBy made) t →
    SamePosition t made.start after ∧
      (∀ account, Lp.ApprovedOrOwner after account t → Lp.ApprovedOrOwner made.start account t) ∧
      ∀ nested nestedInside nestedAfter,
        Item.call nested nestedInside nestedAfter ∈ everywhere inside →
        ∀ account, Lp.ApprovedOrOwner nested.start account t →
          Lp.ApprovedOrOwner made.start account t

/-- **After block `readAt`, position `t` is kept by the accounts that may act on it at the
reading.**

1. In every block after `readAt`, the accounts that may act on `t` in `read` leave it alone and let
   nobody in, at the ends of their calls and inside them. Conduct, of the owner and of the accounts
   the owner's side had let in by the reading.
   Whether a given account is one of them is read (`ownerOf`, `getApproved`, `isApprovedForAll`).
2. In every block after `readAt`, the position manager accepts no signature by the owner. Conduct,
   of whoever holds the owner's key: sign no permit. For an owner that has signed one, the
   statement does not speak. (That nobody else can produce such a signature is virtually certain.)
3. In every block after `readAt`, no call reaches the position manager from the zero address.
   Virtually certain. -/
def KeptAfter (hist : History) (readAt : Nat) (t : U256) (read : World) : Prop :=
  (∀ blk ∈ hist.runs.drop (readAt + 1), KeptBy read t (blockDid blk)) ∧
    (∀ blk ∈ hist.runs.drop (readAt + 1), NoSignatureAccepted (Lp.owner read t) (blockDid blk)) ∧
    ∀ blk ∈ hist.runs.drop (readAt + 1), NoCallFromZero (blockDid blk)

/-- **The hash premise of a position**: for the manager and for the position manager, what it
hashed in the history, the storage words that hold position `t` as read in `w` (with the operator
word of account `a`), and its constants are kept apart: more than 8 slots from each other, clear of
the plain slots, and clear of the top of the slot space. It is the withdrawal statement's hash
premise with no transaction. -/
def PositionSlotsApart (hist : History) (w : World) (t : U256) (a : Address) : Prop :=
  WithdrawalSlotsApart hist w t a []

/-- **The hash premise for whoever calls the position manager after block `readAt`**: for each
account that sends it a call in a later block, the position manager's storage slots are kept apart
with that account's operator word for the owner among the watched words (`PosmSlotsApart`). So no
write lands on the word that would make the caller an operator. Virtually certain, for the
accounts that do call: it fails only if a hash lands within 8 slots of another. -/
def CallersSlotsApart (hist : History) (readAt : Nat) (read : World) (t : U256) : Prop :=
  ∀ blk ∈ hist.runs.drop (readAt + 1), ∀ made inside after,
    Item.call made inside after ∈ everywhere (blockDid blk) → Lp.RunsPosm made.message.context →
    PosmSlotsApart hist read t (sentBy made) []

/-! ## 4. Where the second conclusion is read -/

/-- **A world seen after block `readAt`**: the end of block `readAt` or of a later block; or the
world in which a call made in a later block starts, wherever the call is nested and whether or not
it succeeded. The second is where the withdrawal statement's conduct premise asks who may act
on a position. -/
inductive SeenAfter (hist : History) (readAt : Nat) : World → Prop
  /-- The end of block `later`, which is `readAt` or after it. -/
  | blockEnd (later : Nat) (notBefore : readAt ≤ later) (inHist : later < hist.runs.length) :
      SeenAfter hist readAt (stateWorld hist.runs[later].post.state)
  /-- Where a call starts, among what block `later`, which is after `readAt`, did. -/
  | callStart (later : Nat) (isLater : readAt < later) (inHist : later < hist.runs.length)
      (made : Call) (inside : List Item) (after : World)
      (inBlock : Item.call made inside after ∈ everywhere (blockDid hist.runs[later])) :
      SeenAfter hist readAt made.start

/-! ## 5. A position stays as it is, and closed -/

/-- **Uniswap v4: a position stays as it is, and closed, while those who may act on it keep it
so.** The owner of a position reads it at the end of a block. If the accounts that may act on it
then leave it alone and let nobody in, not even for the length of a call, and the owner signs no
permit, then at the end of every later block it is exactly as read, and nobody may act on it who
could not at the reading.

The statement, part by part, with how a reader standing at the end of a block settles each:

1. `UnderManagerForks`. Read, for the blocks so far; for those to come it bounds how far ahead the
   statement speaks.
2. `ContractsInPlaceBy`: the two contracts are in place by the end of block `readAt`. Read.
3. `ExistsAtBlockEnd`: at the end of block `readAt` the position exists. Read.
4. `KeptAfter`: afterwards the accounts that may act on it at the reading leave it alone and let
   nobody in, at the ends of their calls and inside them; no signature by the owner is accepted;
   and no call comes from the zero address. Conduct, and virtually certain.
5. `PositionSlotsApart`: the hash premise of the position. Virtually certain.
6. `CallersSlotsApart`: the hash premise for whoever calls the position manager afterwards.
   Virtually certain.
7. Then at the end of every later block the position is the same (`SamePosition`), and
8. in every world seen afterwards (`SeenAfter`), an account whose operator word is kept apart may
   act on the position only if it could at the reading.

So a position changes, or lets somebody new in, only if an account that could act on it at the
reading does that; the owner signed a permit; two hashes land within 8 slots of each other; a call
comes from the zero address; or the chain has moved to a fork not on the list.

What it does not say: that the fees owed stay the same (they grow as the pool trades); and who the
accounts that may act at the reading are, beyond what a reader reads of any one account.

**Statement only.** -/
def v4_position_kept_headline : Prop :=
  ∀ -- The chain so far, with whatever blocks come after the reading.
    (hist : History)
    -- Three blocks of it: the two at whose ends the manager and the position manager are read
    -- fresh, and the one at whose end the owner reads the position.
    (freshAt posmFreshAt readAt : Nat)
    -- The position, and the world it is read in.
    (t : U256) (read : World),
    UnderManagerForks hist → ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    ExistsAtBlockEnd hist readAt t read →
    KeptAfter hist readAt t read →
    PositionSlotsApart hist read t (Lp.owner read t) → CallersSlotsApart hist readAt read t →
    -- A later block, and the world at its end.
    (∀ (later : Nat) (atEnd : World), readAt ≤ later → AtBlockEnd hist later atEnd →
        SamePosition t read atEnd) ∧
      -- A world seen afterwards, and an account.
      ∀ (seen : World) (account : Address), SeenAfter hist readAt seen →
        PosmSlotsApart hist read t account [] →
        Lp.ApprovedOrOwner seen account t → Lp.ApprovedOrOwner read account t

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_position_kept_headline
#assurance_surface Blanc.V4.Headline.v4_position_kept_headline

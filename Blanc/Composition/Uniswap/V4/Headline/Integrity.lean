import Blanc.Composition.Uniswap.V4.Headline.Withdrawal

/-!
# Uniswap v4 integrity for a liquidity provider: a position stays as it is, and closed

`v4_position_kept_headline`, in section 5, is a **statement only**, drafted on 2026-12-10. The
user chose it that day in place of the two statements first drafted (the last paragraph of
"Choices to judge"). Its text awaits the user's review, and it is not proved. Its conduct premise
was repaired the same day ("The repair of the conduct premise", below), and its premise about
signatures was narrowed ("The owner signs no permit for the position", below).

`v4_position_kept_throughout`, in section 6, is its companion, also a **statement only**: the same
premises and the same conclusion, read up to a withdrawal and inside it ("The companion", below).

## What it says

The owner of a position reads it at the end of a block. If the accounts that may act on the
position then leave it alone and let nobody in, not even for the length of one of their calls, and
the owner signs no permit for it and no permit-for-all, then:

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
which gives it, is in `Headline/Conduct.lean`.

## The companion: up to a withdrawal and inside it (2026-12-10)

The statement of section 5 reads completed blocks. The withdrawal statement
(`v4_withdraws_headline`) asks that nobody who may act on the position touches it over a longer
span: the blocks after the reading, the block in progress up to the withdrawal, and what outside
code does inside the withdrawal. `v4_position_kept_throughout` (section 6) reads integrity over
exactly that span (`OverWithdrawalSpan`). Its premises are integrity's, asked over the span, with
what the withdrawal statement already fixes about the transaction. Its conclusion is integrity's,
over the span:

* where the withdrawal's transaction starts, the position is exactly as read, and nobody may act
  on it who could not at the reading;
* over the span, wherever a call starts, nobody may act on it who could not at the reading; and
* over the span, whoever may act on the position when their call to the position manager starts
  leaves it the same.

The last is the form the withdrawal statement asked before 2026-12-11, with "the same" where it
asked less: its two old conduct premises follow from this conclusion alone
(`v4_kept_gives_left_alone`, `Headline/Conduct.lean`, which is proved). No active statement asks
them now. Since 2026-12-11 the withdrawal statement asks `KeptAsReadThroughout`, which is this
companion's conduct premise (`KeptThroughout`) for the world at the reading
(`keptAsReadThroughout_of_keptThroughout`), and which the one conduct premise gives
(`v4_conduct_gives_kept_throughout`, proved). Only the parked Safe statement
(`Headline/WithdrawalVia.lean`) still asks the old premises.

The block-end reading of section 5 is unchanged.

## Choices to judge

* **Conduct is asked of the accounts that may act on the position at the reading**: a set fixed
  by one world, in which any account's membership is three reads (`ownerOf`, `getApproved`,
  `isApprovedForAll`). So an owner at a block's end can say whose conduct she is asking for. The
  derivation is in the goal store, `reports/v4-integrity-situated-test-20261210.md`.
* **The price is a second hash premise** (`CallersSlotsApart`): for each account that calls the
  position manager afterwards, the word that would make that account an operator is kept apart
  from every other slot.
* **The owner signs no permit for the position** (`NoPermitAccepted`): in the blocks after the
  reading the position manager accepts no permit for the position and no permit-for-all that
  names an operator for its owner. For an owner that has signed one of those, the statement does
  not speak. As first drafted this premise counted every signature by the owner that the position
  manager found good, also a permit for another position. It was narrowed on 2026-12-10 to the
  two signatures that give leave to act on this position. That is the signature part of the one
  conduct premise (`OwnersSideSendsNothing`, `Headline/Conduct.lean`), word for word
  (`PermitAccepted`). The premise is weaker, so the statement says more: the owner may sign
  anything else.
* **The first conclusion is read at later blocks' ends only.** Inside a call by an account that
  may act on the position, the position can differ from the reading and be put back before the
  call returns (a decrease and an increase in one request); the conduct premise speaks of the
  call as a whole.
* **The second conclusion is also read wherever a call of a later block starts** (`NobodyNewInState`).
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
* **Integrity inside a transaction other than the owner's withdrawal.** The companion reads the
  inside of one transaction: the withdrawal the withdrawal statement is about. The owner's own
  request changes the position, so the conduct premise cannot be asked of that transaction as a
  whole; it is asked of what outside code does inside it, and that the position manager's own
  code lets nobody in while it serves the request is for the proof. A form for any transaction
  would need a premise about the request it carries, and none is drafted.

## The pool read as initialized (2026-12-11)

That a position's pool and range are never rewritten needs its pool key to be filed: the position
manager rewrites a filed key only while its tick spacing reads zero. Proving that from the past
fails: code at the zero address that answers ERC-1271 lets a permit and `transferFrom(0, …)` give a
token that was never minted an owner, with no filed key. So, by the user's decision of 2026-12-11,
the reading includes it: at the end of block `readAt` the position's pool key has a tick spacing
that is not zero (`ExistsAtBlockEnd`), as every pool that can be initialized has. The premises the
proof from the past needed (no call from the zero address before the reading, and the hash premise
for the zero address's operator words) are gone; the zero-address premise is asked from the
reading on, as the withdrawal statement asks it.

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

/-- **Position `t` is the same in two states.**

1. The same owner.
2. The same pool and range.
3. The same liquidity.
4. Fees counted from the same point, on each side: the position's fee snapshot.
5. A subscriber in both or in neither.
6. The same subscriber.
7. The same record word, above its flag byte: the position manager files `t` under the same pool.
   (Added on 2026-12-11. Without it a call could burn `t` and mint it again under another pool key
   of the same pool and range, which leaves 1 to 6 as they were.) -/
def SamePositionState (t : U256) (before after : State) : Prop :=
  Lp.ownerAt after t = Lp.ownerAt before t ∧ Lp.positionAt after t = Lp.positionAt before t ∧
    Lp.liquidityAt after t = Lp.liquidityAt before t ∧
    (∀ side : Side, positionLastAt after (Lp.positionAt after t) side.idx =
      positionLastAt before (Lp.positionAt before t) side.idx) ∧
    Lp.hasSubscriberAt after t = Lp.hasSubscriberAt before t ∧
    Lp.subscriberAt after t = Lp.subscriberAt before t ∧
    Posm.infoAt after t / 2 ^ 8 = Posm.infoAt before t / 2 ^ 8

/-- Position `t` is the same in the states of two execution worlds. -/
def SamePosition (t : U256) (before after : World) : Prop :=
  SamePositionState t before.state after.state

/-! ## 2. What is read -/

/-- **At the end of block `readAt` the position exists, in world `w`, in a pool that can be
initialized**: it has an owner, and its pool key's tick spacing is not zero (every pool that can be
initialized has a tick spacing of at least 1). How it is settled: read. -/
def ExistsAtBlockEnd (hist : History) (readAt : Nat) (t : U256) (w : World) : Prop :=
  AtBlockEnd hist readAt w ∧ Lp.owner w t ≠ 0 ∧ (Lp.poolKey w t).tickSpacing.val ≠ 0

/-! ## 3. The conduct asked, and what is virtually certain -/

/-- `permit(address,uint256,uint256,uint256,bytes)`: an approval of one position by its owner's
signature. -/
def selPermit : Nat := selector "permit(address,uint256,uint256,uint256,bytes)"

/-- `permitForAll(address,address,bool,uint256,uint256,bytes)`: an operator for an owner by the
owner's signature. -/
def selPermitForAll : Nat := selector "permitForAll(address,address,bool,uint256,uint256,bytes)"

/-- **In this call the position manager accepted a signature that lets an account act on
position `t` of `owner`**: the call ran the position manager's code and succeeded, and it is

1. `permit` for `t`, which approves an address for `t` on its owner's signature; or
2. `permitForAll` for `owner` with the flag set, which names an operator for `owner` on `owner`'s
   signature.

The position manager checks the signature in both and fails the call if it is not the owner's. -/
def PermitAccepted (owner : Address) (t : U256) (made : Call) : Prop :=
  let cd := made.message.context.calldata
  Lp.RunsPosm made.message.context ∧ succeeded made.result = true ∧
    ((calldataSelector cd = selPermit ∧ calldataWord cd 1 = t.toNat) ∨
      (calldataSelector cd = selPermitForAll ∧ wordAddr (calldataWord cd 0) = owner ∧
        calldataWord cd 2 ≠ 0))

/-- **The position manager accepts no permit for position `t` and no permit-for-all for `owner`**,
in what code did: in no call did it accept a signature that lets an account act on `t`
(`PermitAccepted`).

A signature for anything else is not counted: a permit for another position, a permit-for-all
that withdraws an operator, a signature the position manager only passes on. -/
def NoPermitAccepted (owner : Address) (t : U256) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items → ¬ PermitAccepted owner t made

/-- **The accounts that may act on position `t` at the reading leave it alone and let nobody in**,
in what code did: every call to the position manager sent by an account that may act on `t` in
state `read` (its owner there, the address approved for it there, an operator of its owner there)

1. leaves `t` the same (`SamePosition`), from the world the call starts in to the world its caller
   resumes in,
2. lets nobody in: whoever may act on `t` when its caller resumes could when the call started, and
3. lets nobody in for the length of the call either: wherever a call made inside it starts,
   however deep, whoever may act on `t` there could when the call started. (Added on 2026-12-10.
   Without it an owner could hand the position to a contract that hands it back before the
   owner's call returns, and the contract could act on it in between.)

An account whose operator word is not kept apart (`PosmSlotsApart`, with what the position manager
hashed in `run`) is outside parts 2 and 3, as in `NobodyNewIn`.

Calls by anyone else are not mentioned: that they can do none of this is the statement. An
account that sends the position manager nothing makes this true of itself.

It is phrased by what the calls do. `OwnersSideSendsNothing` (`Headline/Conduct.lean`) is the
premise about what the accounts send, and is stated to give this one. -/
def KeptByState (hist : History) (read : State) (t : U256) (run items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    Lp.RunsPosm made.message.context → Lp.ApprovedOrOwnerAt read (sentBy made) t →
    SamePositionState t made.start.state after.state ∧
      (∀ account, PosmSlotsApartState hist read t account run →
        Lp.ApprovedOrOwnerAt after.state account t → Lp.ApprovedOrOwnerAt made.start.state account t) ∧
      ∀ nested nestedInside nestedAfter,
        Item.call nested nestedInside nestedAfter ∈ everywhere inside →
        ∀ account, PosmSlotsApartState hist read t account run →
          Lp.ApprovedOrOwnerAt nested.start.state account t → Lp.ApprovedOrOwnerAt made.start.state account t

/-- The owner's side keeps the position, with its authority read in an execution world. -/
def KeptBy (hist : History) (read : World) (t : U256) (run items : List Item) : Prop :=
  KeptByState hist read.state t run items

/-- **After block `readAt`, position `t` is kept by the accounts that may act on it at the
reading.**

1. In every block after `readAt`, the accounts that may act on `t` in `read` leave it alone and let
   nobody in, at the ends of their calls and inside them. Conduct, of the owner and of the accounts
   the owner's side had let in by the reading.
   Whether a given account is one of them is read (`ownerOf`, `getApproved`, `isApprovedForAll`).
2. In every block after `readAt`, the position manager accepts no permit for `t` and no
   permit-for-all that names an operator for the owner (`NoPermitAccepted`). Conduct, of whoever
   holds the owner's key: sign neither. For an owner that has signed one, the statement does not
   speak. Any other signature is free. (That nobody else can produce the owner's signature is
   virtually certain.)
3. In every block after `readAt`, no call reaches the position manager from the zero address.
   Virtually certain. -/
def KeptAfter (hist : History) (readAt : Nat) (t : U256) (read : State) : Prop :=
  (∀ blk ∈ hist.runs.drop (readAt + 1), KeptByState hist read t [] (blockDid blk)) ∧
    (∀ blk ∈ hist.runs.drop (readAt + 1), NoPermitAccepted (Lp.ownerAt read t) t (blockDid blk)) ∧
    ∀ blk ∈ hist.runs.drop (readAt + 1), NoCallFromZero (blockDid blk)

/-- **The hash premise of a position**: for the manager and for the position manager, what it
hashed in the history, the storage words that hold position `t` as read in `w` (with the operator
word of account `a`), and its constants are kept apart: more than 8 slots from each other, clear of
the plain slots, and clear of the top of the slot space. It is the withdrawal statement's hash
premise with no transaction. -/
def PositionSlotsApart (hist : History) (w : World) (t : U256) (a : Address) : Prop :=
  WithdrawalSlotsApart hist w t a []

/-- **The hash premise for whoever calls the position manager**, in what code did: for each
account that sends it a call, the position manager's storage slots are kept apart with that
account's operator word for the owner among the watched words. -/
def CallersSlotsApartInState (hist : History) (read : State) (t : U256) (run items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    Lp.RunsPosm made.message.context → PosmSlotsApartState hist read t (sentBy made) run

/-- The callers' hash premise, with the position read in an execution world. -/
def CallersSlotsApartIn (hist : History) (read : World) (t : U256) (run items : List Item) : Prop :=
  CallersSlotsApartInState hist read.state t run items

/-- **The hash premise for whoever calls the position manager after block `readAt`**: for each
account that sends it a call in a later block, its operator word for the owner is among the
watched words. Virtually certain, for the accounts that do call: it fails only if a hash lands
within 8 slots of another. -/
def CallersSlotsApartState (hist : History) (readAt : Nat) (read : State) (t : U256) : Prop :=
  ∀ blk ∈ hist.runs.drop (readAt + 1), CallersSlotsApartInState hist read t [] (blockDid blk)

/-- The later callers' hash premise, with the position read in an execution world. -/
def CallersSlotsApart (hist : History) (readAt : Nat) (read : World) (t : U256) : Prop :=
  CallersSlotsApartState hist readAt read.state t

/-! ## 4. Who may act where a call starts -/

/-- **Nobody new may act on position `t`, wherever a call starts**, in what code did: in the state
any call among `items` starts in, however deep the call, an account whose operator word is kept
apart (`PosmSlotsApartState`, with what the position manager hashed in `run`) may act on `t` only
if it could in state `read`. -/
def NobodyNewInState (hist : History) (read : State) (t : U256) (run items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    ∀ account, PosmSlotsApartState hist read t account run →
      Lp.ApprovedOrOwnerAt made.start.state account t → Lp.ApprovedOrOwnerAt read account t

/-- Nobody new may act where a call starts, with the authority at the reading taken from an
execution world. -/
def NobodyNewIn (hist : History) (read : World) (t : U256) (run items : List Item) : Prop :=
  NobodyNewInState hist read.state t run items

/-! ## 5. A position stays as it is, and closed -/

/-- **Uniswap v4: a position stays as it is, and closed, while those who may act on it keep it
so.** The owner of a position reads it at the end of a block. If the accounts that may act on it
then leave it alone and let nobody in, not even for the length of a call, and the owner signs no
permit for it and no permit-for-all, then at the end of every later block it is exactly as read,
and nobody may act on it who could not at the reading.

The statement, part by part, with how a reader standing at the end of a block settles each:

1. `UnderManagerForks`. Read, for the blocks so far; for those to come it bounds how far ahead the
   statement speaks.
2. `ContractsInPlaceBy`: the two contracts are in place by the end of block `readAt`. Read.
3. The indexed block-end state has an owner for the position and a nonzero tick spacing for
   its pool key. Read.
4. `KeptAfter`: afterwards the accounts that may act on it at the reading leave it alone and let
   nobody in, at the ends of their calls and inside them; no permit for the position and no
   permit-for-all for its owner is accepted; and no call comes from the zero address. Conduct, and
   virtually certain.
5. `WithdrawalSlotsApartState` keeps the position’s storage slots apart. Virtually certain.
6. `CallersSlotsApartState` covers each later caller of the position manager.
   Virtually certain.
7. At the end of the reading block and of every later block, the position is the same and an
   account whose operator word is kept apart may act on it only if it could at the reading.
8. At every call start in a later block, the same restriction on who may act holds (`NobodyNewInState`).

So a position changes, or lets somebody new in, only if an account that could act on it at the
reading does that; the owner signed a permit for it, or a permit-for-all; two hashes land within
8 slots of each other; a call comes from the zero address after the reading; or the chain has moved to a fork not on the list.

What it does not say: that the fees owed stay the same (they grow as the pool trades); and who the
accounts that may act at the reading are, beyond what a reader reads of any one account.

**Statement only.** -/
def v4_position_kept_headline : Prop :=
  ∀ -- The chain so far, with whatever blocks come after the reading.
    (hist : History)
    -- Three blocks of it: the two at whose ends the manager and the position manager are read
    -- fresh, and the one at whose end the owner reads the position.
    (freshAt posmFreshAt readAt : Nat)
    (t : U256) (inHist : readAt < hist.runs.length),
    let read := hist.runs[readAt].post.state
    UnderManagerForks hist → ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    (Lp.ownerAt read t ≠ 0 ∧ (Lp.poolKeyAt read t).tickSpacing.val ≠ 0) →
    KeptAfter hist readAt t read →
    WithdrawalSlotsApartState hist read t (Lp.ownerAt read t) [] →
    CallersSlotsApartState hist readAt read t →
    (∀ later, readAt ≤ later → ∀ laterInHist : later < hist.runs.length,
        SamePositionState t read hist.runs[later].post.state) ∧
      (∀ later, readAt ≤ later → ∀ laterInHist : later < hist.runs.length,
        ∀ account, PosmSlotsApartState hist read t account [] →
          Lp.ApprovedOrOwnerAt hist.runs[later].post.state account t → Lp.ApprovedOrOwnerAt read account t) ∧
      ∀ later, readAt < later → ∀ laterInHist : later < hist.runs.length,
        NobodyNewInState hist read t [] (blockDid hist.runs[later])

/-! ## 6. The same, up to a withdrawal and inside it

The withdrawal statement asks conduct over a longer span than section 5 reads. This section reads
integrity's premises and its conclusion over exactly that span. -/

/-- **`P` holds of each stretch the withdrawal statement's conduct premises read.**

1. What each block after `readAt` did.
2. What the block in progress did before the transaction.
3. Inside what the transaction tried: what code did inside each call the two contracts made to
   outside code (the subscriber being told of its removal, a token, the recipient).

The withdrawal's own calls to the position manager are in none of the three. -/
def OverWithdrawalSpan (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (P : List Item → Prop) : Prop :=
  (∀ blk ∈ hist.runs.drop (readAt + 1), P (blockDid blk)) ∧ P (didSoFar landing) ∧
    ∀ c ∈ contractCalls [attempt execution], ¬ Lp.Ours c.call.message.context → P c.inside

/-- The withdrawal statement's conduct premise is `LeftAlone` over exactly that span. -/
theorem leftAloneThroughout_iff_overWithdrawalSpan (hist : History) (readAt : Nat)
    (landing : BlockInProgress hist) (execution : TopLevel.Execution) (t : U256) :
    LeftAloneThroughout hist readAt landing execution t ↔
      OverWithdrawalSpan hist readAt landing execution (LeftAlone t) := by
  unfold LeftAloneThroughout LeftAloneBefore LeftAloneInside OverWithdrawalSpan
  exact and_assoc

/-- **Integrity's conduct premise, over the withdrawal's span.** How it is settled: conduct, as in
`KeptAfter`.

1. Over the span, the accounts that may act on `t` in `read` leave it alone and let nobody in, at
   the ends of their calls and inside them (`KeptBy`).
2. Over the span, the position manager accepts no permit for `t` and no permit-for-all that names
   an operator for the owner (`NoPermitAccepted`).

The owner's own withdrawal is not in the span, so sending it does not break part 1. -/
def KeptThroughoutAt (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (read : State) (t : U256) : Prop :=
  OverWithdrawalSpan hist readAt landing execution
      (KeptByState hist read t (didSoFar landing ++ [attempt execution])) ∧
    OverWithdrawalSpan hist readAt landing execution (NoPermitAccepted (Lp.ownerAt read t) t)

/-- The integrity conduct premise over the span, with the reading taken from an execution world. -/
def KeptThroughout (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (read : World) (t : U256) : Prop :=
  KeptThroughoutAt hist readAt landing execution read.state t

/-- **The hash premises over the withdrawal's span.** How it is settled: virtually certain.

1. The withdrawal's own, for the position as read (`SlotsApartAsRead`).
2. For whoever calls the position manager in the span: its operator word is kept apart too, from
   what the position manager hashed in the history, in the block so far and in what the
   transaction tried. -/
def SpanSlotsApartAt (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (held : Holding) (read : State) : Prop :=
  SlotsApartAsRead hist readAt landing held (attempt execution) ∧
    OverWithdrawalSpan hist readAt landing execution
      (CallersSlotsApartInState hist read held.t (didSoFar landing ++ [attempt execution]))

/-- The hash premises over the span, with the callers' premise read in an execution world. -/
def SpanSlotsApart (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (held : Holding) (read : World) : Prop :=
  SpanSlotsApartAt hist readAt landing execution held read.state

/-- **Whoever may act on position `t` when their call starts leaves it the same**, in what code
did: every call to the position manager sent by an account that may act on `t` where the call
starts (its owner there, the address approved for it there, an operator of its owner there) leaves
`t` the same (`SamePosition`), from the world the call starts in to the world its caller resumes
in.

It is the withdrawal statement's `LeftAlone` with `SamePosition` where that has `Keeps`: the same
calls, and more said of each. So it gives `LeftAlone` (`leftAlone_of_leftTheSame`).

`KeptBy` asks the same of the accounts that may act in the reading's world. This says it of
whoever may act where each call starts, which is what a reader of the withdrawal statement is
asked. -/
def LeftTheSame (t : U256) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    Lp.RunsPosm made.message.context → Lp.ApprovedOrOwnerAt made.start.state (sentBy made) t →
    SamePositionState t made.start.state after.state

/-- A position that is the same is a position left as its owner had it. -/
theorem keeps_of_samePosition {t : U256} {before after : World}
    (same : SamePosition t before after) : Keeps t before after := by
  unfold Keeps
  exact And.intro same.1 (And.intro (Nat.le_of_eq same.2.2.1.symm) same.2.2.2.2.1)

/-- **`LeftTheSame` gives the withdrawal statement's `LeftAlone`**, over the same calls. -/
theorem leftAlone_of_leftTheSame {t : U256} {items : List Item} (same : LeftTheSame t items) :
    LeftAlone t items :=
  fun made inside after seen toPosm mayAct =>
    keeps_of_samePosition (same made inside after seen toPosm mayAct)

/-- **From the reading to the withdrawal and inside it, position `t` stays as read and closed.**
It is the conclusion of `v4_position_kept_headline`, over the span the withdrawal statement's
conduct premises read.

1. Where the block's next transaction starts, the position is the same as in `read`
   (`SamePosition`). The first conclusion, at the landing.
2. There, an account whose operator word is kept apart may act on it only if it could in `read`.
   The second conclusion, at the landing.
3. Over the span, the same in the world each call starts in (`NobodyNewIn`). The second
   conclusion, inside the span.
4. Over the span, whoever may act on the position when their call to the position manager starts
   leaves it the same (`LeftTheSame`). This is the form the withdrawal statement reads.

Part 4 adds no new fact to part 3 and the conduct premise: by part 3 a sender that may act where
its call starts could at the reading, and the conduct premise (`KeptBy`, part 1) says its call
leaves the position the same. It is stated so that the withdrawal's conduct premises follow from
this conclusion alone.

The position is not said to be as read inside the withdrawal: there the owner's own request is
changing it. -/
def ClosedAndSameThroughoutAt (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (read : State) (t : U256) : Prop :=
  SamePositionState t read landing.state ∧
    (∀ account, PosmSlotsApartState hist read t account (didSoFar landing ++ [attempt execution]) →
      Lp.ApprovedOrOwnerAt landing.state account t → Lp.ApprovedOrOwnerAt read account t) ∧
    OverWithdrawalSpan hist readAt landing execution
      (NobodyNewInState hist read t (didSoFar landing ++ [attempt execution])) ∧
    OverWithdrawalSpan hist readAt landing execution (LeftTheSame t)

/-- The integrity conclusion over the span, with the reading taken from an execution world. -/
def ClosedAndSameThroughout (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (read : World) (t : U256) : Prop :=
  ClosedAndSameThroughoutAt hist readAt landing execution read.state t

/-- **Uniswap v4: a position stays as it is, and closed, up to its owner's withdrawal and inside
it.** The companion of `v4_position_kept_headline`. The owner of a position reads it at the end of
a block and later sends the withdrawal. If the accounts that may act on the position at the
reading leave it alone and let nobody in, in the blocks after the reading, in the withdrawal's
block before it, and in what outside code does inside the withdrawal, and the owner signs no
permit for it and no permit-for-all, then: where the withdrawal's transaction starts the position
is exactly as read; nobody may act on it who could not at the reading, there and wherever a call
of the span starts; and whoever may act on it when their call starts leaves it the same.

The statement, part by part, with how a reader standing at the end of a block settles each:

1. `UnderManagerForks`. Read, for the blocks so far.
2. `ReadAtBlockEnds`: the two contracts fresh, and the position at the end of block `readAt`.
   Read.
3. `read` names the state at the end of block `readAt`.
4. `Sends`: the owner sends the withdrawal as the next transaction of the block in progress.
   Chosen. It fixes what the position manager's own code does inside the transaction.
5. `IsRun`: `execution` is the run of that transaction's call.
6. `KeptThroughout`: integrity's conduct premise, over the span. Conduct.
7. `NoCallFromZeroThroughout`: no call reaches the position manager from the zero address, from
   the reading on. Virtually certain.
8. `SpanSlotsApart`: the hash premises over the span. Virtually certain.
9. Then `ClosedAndSameThroughout`: integrity's conclusion, over the span.

Parts 1 to 5, 7 and the first half of 8 are premises of the withdrawal statement itself. Parts 6
and 8 are the premises of `v4_position_kept_headline` (`KeptAfter`, `PositionSlotsApart`,
`CallersSlotsApart`), asked over the span and with what is hashed in the block in progress.

Its conduct premise, part 6, is for the world at the reading the withdrawal statement's own
(`KeptAsReadThroughout`, by `keptAsReadThroughout_of_keptThroughout`, `Headline/Conduct.lean`), so
the withdrawal statement does not need this conclusion. `v4_kept_gives_left_alone`
(`Headline/Conduct.lean`, proved) turns the conclusion into `LeftAloneBefore` and
`LeftAloneInside`, the withdrawal statement's conduct premises before 2026-12-11, which only the
parked Safe statement still asks.

What it does not say: anything about the position inside the withdrawal, beyond who may act on
it; and anything about a transaction other than this withdrawal.

**Statement only.** -/
def v4_position_kept_throughout : Prop :=
  ∀ -- Any gas figure: `Sends` names one, and nothing here depends on which.
    (gasFigure : Lp.GasFigure)
    -- The chain so far, and three blocks of it, as in the withdrawal statement.
    (hist : History) (freshAt posmFreshAt readAt : Nat)
    -- What the owner read of the position, and what she asks for.
    (held : Holding) (ask : Ask)
    -- The block the withdrawal lands in, her transaction, and the run of its call.
    (landing : BlockInProgress hist) (tx : Jaune.Transaction)
    (execution : TopLevel.Execution) (inHist : readAt < hist.runs.length),
    let read := hist.runs[readAt].post.state
    UnderManagerForks hist → ReadAtBlockEnds hist freshAt posmFreshAt readAt held →
    Sends gasFigure landing tx held ask → IsRun landing tx execution →
    KeptThroughoutAt hist readAt landing execution read held.t →
    NoCallFromZeroThroughout hist readAt landing execution →
    SpanSlotsApartAt hist readAt landing execution held read →
    ClosedAndSameThroughoutAt hist readAt landing execution read held.t

end Blanc.V4.Headline

/-! ## Checks of the constants the bytes fix -/

namespace Blanc.V4.Headline

open Blanc.Chain Blanc.V4

-- The two permit selectors against their ABI derivation, and in the certified runtime's
-- dispatcher (`PUSH4` at the byte named).
#guard selPermit = 0x0f5730f1
#guard (Posm.code.toList.drop 106).take 5 = 0x63 :: (wordOf selPermit).drop 28
#guard selPermitForAll = 0x3aea60f0
#guard (Posm.code.toList.drop 194).take 5 = 0x63 :: (wordOf selPermitForAll).drop 28

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_position_kept_headline
#assurance_surface Blanc.V4.Headline.v4_position_kept_headline
#assert_surface_clean Blanc.V4.Headline.v4_position_kept_throughout

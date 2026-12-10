import Blanc.Uniswap.V4.Headline.IntegrityAdditions
import Blanc.Uniswap.V4.Headline.FeesOwed

/-!
# Uniswap v4: the one conduct premise of the provider's statements

**Statements only**, drafted on 2026-12-10 for the user's review, after the second review of that
day (points 2, 3 and 8). Nothing here is approved, and nothing here is proved.

## Why this file

Three statements for a provider each ask conduct of the provider's own side, and each asked it
by outcome:

* integrity (`v4_position_kept_headline`) asks `KeptBy`: each call of the owner's side leaves the
  position the same and lets nobody in;
* withdrawal (`v4_withdraws_headline`) asks `LeftAlone`: each call by an account that may act on
  the position leaves it as its owner had it;
* the summed fee statement (`v4_fees_accrue_undisturbed`) asks `Undisturbed`: no liquidity call on
  the position takes effect.

A premise in that form asks the reader for part of what the theorem is to tell them. A provider
who owns two positions and sends a routine request on one would have to know already that the
request leaves the other alone.

## What is here

1. **One premise about what the owner's side sends** (`OwnersSideSendsNothing`, section 2). The
   owner's side is the accounts that may act on the position at the reading: its owner, the
   address approved for it, the operators of its owner. They send the position manager no request
   that names the position; the owner names no operator; and the position manager accepts no
   permit for the position and no permit-for-all for its owner, which an owner who signs neither
   settles. The owner's side settles it from what it sends and signs.
2. **Three lemmas, stated** (section 4): that premise gives each statement's own conduct premise,
   over the span that statement reads: `v4_conduct_gives_kept`, `v4_conduct_gives_left_alone`,
   `v4_conduct_gives_undisturbed`.
3. **The lemma that joins integrity to withdrawal, stated** (section 5, `v4_kept_gives_left_alone`):
   integrity's premises, read over the withdrawal's span, give the withdrawal statement's two
   conduct premises exactly (`LeftAloneBefore` and `LeftAloneInside`).

The premises phrased by outcome stay in the three statements, as the weaker premises their
theorems are proved from.

## Choices to judge

* **What "names the position" means** (`NamesPosition`). It is read from the call's data alone.
  For `approve`, the transfers, `subscribe` and `unsubscribe`, the position's number stands in a
  fixed word. For the two entry points that run a list of actions, the data names the position
  unless it is the plain encoding of a list of actions none of which is about it. So an encoding
  the definition does not recognise counts as naming the position. That errs on the side of
  asking more conduct, never less.
* **A bundle is not looked into.** `multicall` runs each call it bundles as a call of its own
  with the same sender, and each of those is asked the same.
* **A request that fails is not counted**, except in what the withdrawal tried: the premise is
  read where each statement reads its own.
* **The signature part reads what the position manager accepted**, since a signature shows only
  when it is used. It counts a permit for this position and a permit-for-all for its owner, and no
  other signature. Integrity's own premise (`NoSignatureAccepted`) counts every signature by the
  owner, also one for another position. So `v4_conduct_gives_kept` concludes `KeptBy` and not all
  of integrity's `KeptAfter`. Whether integrity's premise is narrowed to match is open.
* **The premise allows no top-up and no fee collection.** `Keeps` allows both and `Undisturbed`
  allows neither; the one premise sides with `Undisturbed`.

## A limit of the joining lemma

Integrity's statement reads completed blocks. The withdrawal's conduct premises also read the
block in progress and what the withdrawal tried. `v4_kept_gives_left_alone` therefore takes
integrity's premises over that longer span. For the blocks after the reading it follows from
integrity's statement as it stands. For the block in progress and the inside of the withdrawal it
needs integrity's argument carried there, not integrity's statement.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-! ## 1. What a call to the position manager is about, read from its data -/

/-- `approve(address,uint256)`. -/
def selApprove : Nat := selector "approve(address,uint256)"

/-- `transferFrom(address,address,uint256)`. -/
def selTransferFrom : Nat := selector "transferFrom(address,address,uint256)"

/-- `safeTransferFrom(address,address,uint256)`. -/
def selSafeTransferFrom : Nat := selector "safeTransferFrom(address,address,uint256)"

/-- `safeTransferFrom(address,address,uint256,bytes)`. -/
def selSafeTransferFromData : Nat := selector "safeTransferFrom(address,address,uint256,bytes)"

/-- `subscribe(uint256,address,bytes)`. -/
def selSubscribe : Nat := selector "subscribe(uint256,address,bytes)"

/-- `setApprovalForAll(address,bool)`. -/
def selSetApprovalForAll : Nat := selector "setApprovalForAll(address,bool)"

/-- `permit(address,uint256,uint256,uint256,bytes)`: an approval of one position by its owner's
signature. -/
def selPermit : Nat := selector "permit(address,uint256,uint256,uint256,bytes)"

/-- `permitForAll(address,address,bool,uint256,uint256,bytes)`: an operator for an owner by the
owner's signature. -/
def selPermitForAll : Nat := selector "permitForAll(address,address,bool,uint256,uint256,bytes)"

/-- **A request that runs a list of actions**, as the input of the entry point named:
`modifyLiquidities` with a deadline, or `modifyLiquiditiesWithoutUnlock`. -/
def actionsRequest (entry : Entry) (acts : List PosmAction) : Bytes :=
  match entry with
  | .unlocking deadline =>
    (wordOf selModifyLiquidities).drop 28 ++ wordOf 64 ++ wordOf deadline ++
      Lp.abiBytes (encodeActions acts)
  | .withoutUnlock => (wordOf selModifyLiquiditiesWithoutUnlock).drop 28 ++ encodeActions acts

/-- The addition request of `Headline/IntegrityAdditions.lean` is the request that runs its
actions. -/
theorem additionRequest_eq_actionsRequest (entry : Entry) (move : Addition) (ask : AddAsk)
    (pay : Payment) :
    additionRequest entry move ask pay =
      actionsRequest entry (pay.before ++ move.action ask :: pay.after) := by
  cases entry <;> rfl

/-- **The action is about position `t`**, as far as its bytes show. An action that only settles
is about no position, and neither is a minting (`MINT_POSITION`, `0x02`;
`MINT_POSITION_FROM_DELTAS`, `0x05`), which makes a position with a new number. Any other action
is about the position whose number is the first word of its parameters; one whose parameters are
shorter than a word is counted as about every position. -/
def _root_.Blanc.V4.PosmAction.About (a : PosmAction) (t : U256) : Prop :=
  ¬ a.Settles ∧ a.code ≠ 0x02 ∧ a.code ≠ 0x05 ∧
    (a.params.length < 32 ∨ a.params.take 32 = wordOf t.toNat)

/-- **The call's data names position `t`.**

1. It is `approve` for `t`.
2. It is `transferFrom` or either `safeTransferFrom` for `t`.
3. It is `subscribe` or `unsubscribe` for `t`.
4. It selects `modifyLiquidities` or `modifyLiquiditiesWithoutUnlock`, unless it is the plain
   encoding of a list of actions (`actionsRequest`), shorter than `2^32` bytes, none of which is
   about `t`. Data of another shape counts as naming `t`: the position manager reads offsets and
   lengths through 32-bit masks, and what it makes of such data is not settled here.

`multicall` is not listed: the position manager runs each call of the bundle as a call of its
own, with the same sender. -/
def NamesPosition (t : U256) (cd : Bytes) : Prop :=
  let sel := calldataSelector cd
  (sel = selApprove ∧ calldataWord cd 1 = t.toNat) ∨
    ((sel = selTransferFrom ∨ sel = selSafeTransferFrom ∨ sel = selSafeTransferFromData) ∧
      calldataWord cd 2 = t.toNat) ∨
    ((sel = selSubscribe ∨ sel = selUnsubscribe) ∧ calldataWord cd 0 = t.toNat) ∨
    ((sel = selModifyLiquidities ∨ sel = selModifyLiquiditiesWithoutUnlock) ∧
      ¬ ∃ entry acts, cd = actionsRequest entry acts ∧ cd.length < 2 ^ 32 ∧
        ∀ a ∈ acts, ¬ a.About t)

/-- **The call's data names an operator for its sender**: `setApprovalForAll` with the flag set
(anything but zero in its second word). Withdrawing an operator is not counted. -/
def SetsOperator (cd : Bytes) : Prop :=
  calldataSelector cd = selSetApprovalForAll ∧ calldataWord cd 1 ≠ 0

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

/-! ## 2. The one conduct premise -/

/-- **The owner's side sends nothing about position `t`, and gives nobody leave to act on it**,
in what code did. The owner's side is the accounts that may act on `t` in world `read`: its owner
there, the address approved for it there, the operators of its owner there. Of every call to the
position manager:

1. if one of the owner's side sent it, its data does not name `t` (`NamesPosition`): no transfer,
   no liquidity action, no change of subscriber, and no approval of `t`;
2. if the owner sent it, it names no operator (`SetsOperator`);
3. it is not a permit for `t`, or a permit-for-all for the owner, that the position manager
   accepted (`PermitAccepted`), whoever sent it.

How it is settled: conduct. Parts 1 and 2 are what the accounts send, and each of them can read
it off its own calls. Part 3 is what the owner signs: an owner who signs no permit for `t` and no
permit-for-all makes it true. (That nobody else can produce the owner's signature is virtually
certain.) Whether a given account is one of the owner's side is read (`ownerOf`, `getApproved`,
`isApprovedForAll`).

Requests about other positions, mintings, settling actions, and anything sent to other contracts
are free. -/
def OwnersSideSendsNothing (read : World) (t : U256) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    Lp.RunsPosm made.message.context →
    (Lp.ApprovedOrOwner read (sentBy made) t → ¬ NamesPosition t made.message.context.calldata) ∧
      (sentBy made = Lp.owner read t → ¬ SetsOperator made.message.context.calldata) ∧
      ¬ PermitAccepted (Lp.owner read t) t made

/-- **In every block after `readAt`, the owner's side sends nothing about position `t`.** The span
integrity and the summed fee statement read. -/
def OwnersSideQuietAfter (hist : History) (readAt : Nat) (read : World) (t : U256) : Prop :=
  ∀ blk ∈ hist.runs.drop (readAt + 1), OwnersSideSendsNothing read t (blockDid blk)

/-! ## 3. The span the withdrawal's conduct premises read -/

/-- **`P` holds of each stretch the withdrawal statement's conduct premises read.**

1. What each block after `readAt` did.
2. What the block in progress did before the transaction.
3. Inside what the transaction tried: what code did inside each call the two contracts made to
   outside code (the subscriber being told of its removal, a token, the recipient).

The withdrawal's own calls to the position manager are in none of the three. -/
def OverWithdrawalSpan (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (P : List Item → Prop) : Prop :=
  (∀ blk ∈ hist.runs.drop (readAt + 1), P (blockDid blk)) ∧ P (didSoFar landing) ∧
    ∀ c ∈ callsAmong (ownCalls [attempt execution]), ¬ Lp.Ours c.call.message.context → P c.inside

/-- The withdrawal statement's conduct premise is `LeftAlone` over exactly that span. -/
theorem leftAloneThroughout_iff_overWithdrawalSpan (hist : History) (readAt : Nat)
    (landing : BlockInProgress hist) (execution : TopLevel.Execution) (t : U256) :
    LeftAloneThroughout hist readAt landing execution t ↔
      OverWithdrawalSpan hist readAt landing execution (LeftAlone t) := by
  unfold LeftAloneThroughout LeftAloneBefore LeftAloneInside OverWithdrawalSpan
  exact and_assoc

/-- **From the reading to the withdrawal and inside it, the owner's side sends nothing about
position `t`.** How it is settled: conduct, as `OwnersSideSendsNothing` says. The withdrawal
itself is not in the span, so sending it does not break this. -/
def OwnersSideQuietThroughout (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (read : World) (t : U256) : Prop :=
  OverWithdrawalSpan hist readAt landing execution (OwnersSideSendsNothing read t)

/-- **The hash premise for whoever calls the position manager**, in what code did: for each
account that sends it a call, the position manager's storage slots are kept apart with that
account's operator word for the owner among the watched words (`PosmSlotsApart`). Integrity's
`CallersSlotsApart` is this for each block after the reading. -/
def CallersSlotsApartIn (hist : History) (read : World) (t : U256) (run items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    Lp.RunsPosm made.message.context → PosmSlotsApart hist read t (sentBy made) run

/-- **The hash premises over the withdrawal's span.** How it is settled: virtually certain.

1. The withdrawal's own, for the position as read (`SlotsApartAsRead`).
2. For whoever calls the position manager in the span: its operator word is kept apart too, from
   what the position manager hashed in the history, in the block so far and in what the
   transaction tried. -/
def SpanSlotsApart (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (held : Holding) (read : World) : Prop :=
  SlotsApartAsRead hist readAt landing held (attempt execution) ∧
    OverWithdrawalSpan hist readAt landing execution
      (CallersSlotsApartIn hist read held.t (didSoFar landing ++ [attempt execution]))

/-- **Integrity's conduct premise, over the withdrawal's span.** How it is settled: conduct.

1. Over the span, the accounts that may act on `t` in `read` leave it alone and let nobody in, at
   the ends of their calls and inside them (`KeptBy`).
2. Over the span, the position manager accepts no signature by the owner
   (`NoSignatureAccepted`). -/
def KeptThroughout (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (read : World) (t : U256) : Prop :=
  OverWithdrawalSpan hist readAt landing execution (KeptBy read t) ∧
    OverWithdrawalSpan hist readAt landing execution (NoSignatureAccepted (Lp.owner read t))

/-! ## 4. The one premise gives each statement's own -/

/-- **The one conduct premise gives integrity's.** If, in every block after the reading, the
owner's side sends nothing about the position, then in every such block the accounts that may act
on it at the reading leave it alone and let nobody in, at the ends of their calls and inside them
(`KeptBy`, with the part added on 2026-12-10).

The statement, part by part:

1. `UnderManagerForks`. Read, for the blocks so far.
2. `ContractsInPlaceBy`: the two contracts are in place by the end of block `readAt`. Read.
3. `ExistsAtBlockEnd`: at the end of block `readAt` the position exists, in world `read`. Read.
4. `OwnersSideQuietAfter`: afterwards the owner's side sends nothing about the position. Conduct.
5. No call reaches the position manager from the zero address afterwards. Virtually certain.
6. `PositionSlotsApart`: the hash premise of the position. Virtually certain.
7. `CallersSlotsApart`: the hash premise for whoever calls the position manager afterwards.
   Virtually certain.
8. Then `KeptBy` holds of what every later block did.

Parts 1 to 3 and 5 to 7 are integrity's own premises. They are needed because `KeptBy` speaks of
a call as a whole, and other accounts' calls run inside it: that those cannot change the position
or let anybody in is integrity's argument.

**Statement only.** -/
def v4_conduct_gives_kept : Prop :=
  ∀ -- The chain, with whatever blocks come after the reading.
    (hist : History)
    -- Three blocks of it: the two at whose ends the manager and the position manager are read
    -- fresh, and the one at whose end the owner reads the position.
    (freshAt posmFreshAt readAt : Nat)
    -- The position, and the world it is read in.
    (t : U256) (read : World),
    UnderManagerForks hist → ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    ExistsAtBlockEnd hist readAt t read →
    OwnersSideQuietAfter hist readAt read t →
    (∀ blk ∈ hist.runs.drop (readAt + 1), NoCallFromZero (blockDid blk)) →
    PositionSlotsApart hist read t (Lp.owner read t) → CallersSlotsApart hist readAt read t →
    ∀ blk ∈ hist.runs.drop (readAt + 1), KeptBy read t (blockDid blk)

/-- **The one conduct premise gives the withdrawal's.** If the owner's side sends nothing about
the position from the reading to the withdrawal and inside it, then nobody who may act on the
position touches it over that span (`LeftAloneThroughout`, part 5 of `v4_withdraws_headline`).

The statement, part by part:

1. `UnderManagerForks`. Read, for the blocks so far.
2. `ReadAtBlockEnds`: the two contracts fresh, and the position at the end of block `readAt`.
   Read.
3. `read` is the world at the end of block `readAt`.
4. `Sends`: the owner sends the withdrawal as the next transaction of the block in progress.
   Chosen.
5. `IsRun`: `execution` is the run of that transaction's call.
6. `OwnersSideQuietThroughout`: over the span, the owner's side sends nothing about the position.
   Conduct.
7. `NoCallFromZeroThroughout`. Virtually certain.
8. `SpanSlotsApart`: the hash premises over the span. Virtually certain.
9. Then `LeftAloneThroughout`.

Parts 1 to 5, 7 and the first half of 8 are premises of the withdrawal statement itself.

**Statement only.** -/
def v4_conduct_gives_left_alone : Prop :=
  ∀ -- Any gas figure: the lemma does not depend on it.
    (gasFigure : Lp.GasFigure)
    -- The chain so far, and three blocks of it, as in the withdrawal statement.
    (hist : History) (freshAt posmFreshAt readAt : Nat)
    -- What the owner read of the position, and what she asks for.
    (held : Holding) (ask : Ask)
    -- The block the withdrawal lands in, her transaction, and the run of its call.
    (landing : BlockInProgress hist) (tx : Jaune.Transaction) (admitted : Transaction.Admitted)
    (execution : TopLevel.Execution)
    -- The world the position is read in.
    (read : World),
    UnderManagerForks hist → ReadAtBlockEnds hist freshAt posmFreshAt readAt held →
    AtBlockEnd hist readAt read →
    Sends gasFigure landing tx admitted held ask → IsRun landing tx admitted execution →
    OwnersSideQuietThroughout hist readAt landing execution read held.t →
    NoCallFromZeroThroughout hist readAt landing execution →
    SpanSlotsApart hist readAt landing execution held read →
    LeftAloneThroughout hist readAt landing execution held.t

/-- **The one conduct premise gives the summed fee statement's.** If, in every block after the
reading, the owner's side sends nothing about the position, then no liquidity call on the
position takes effect at any moment of its pool after the reading (`Undisturbed`, part 6 of
`v4_fees_accrue_undisturbed`), however many moments are counted.

The statement, part by part:

1. to 7. As in `v4_conduct_gives_kept`.
8. Then, among the moments of the position's pool from the end of block `freshAt`, none of the
   `count` moments from the end of block `readAt` is a liquidity call on the position as the
   manager's books name it (`Lp.position`: the position manager as owner, the position's number
   as salt).

A reader who wants a moment in a given block takes the history up to that block.

**Statement only.** -/
def v4_conduct_gives_undisturbed : Prop :=
  ∀ -- The chain, with whatever blocks come after the reading.
    (hist : History)
    -- Three blocks of it, as in `v4_conduct_gives_kept`.
    (freshAt posmFreshAt readAt : Nat)
    -- The position, and the world it is read in.
    (t : U256) (read : World),
    UnderManagerForks hist → ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    ExistsAtBlockEnd hist readAt t read →
    OwnersSideQuietAfter hist readAt read t →
    (∀ blk ∈ hist.runs.drop (readAt + 1), NoCallFromZero (blockDid blk)) →
    PositionSlotsApart hist read t (Lp.owner read t) → CallersSlotsApart hist readAt read t →
    -- The position in the manager's books, the moments of its pool, and the place among them of
    -- the end of block `readAt`, as the summed fee statement names them.
    let position := Lp.position read t
    let moments := momentsOnPool hist position.key freshAt
    let place := blockEndPlace hist position.key freshAt readAt
    ∀ count : Nat, Undisturbed moments position place count

/-! ## 5. Integrity gives the withdrawal's conduct premises -/

/-- **Integrity, read over the withdrawal's span, gives the withdrawal statement's two conduct
premises exactly.** If the accounts that may act on the position at the reading keep it
(`KeptBy`) from the reading to the withdrawal and inside it, and no signature by the owner is
accepted, then nobody who may act on the position *when their call starts* touches it: in every
block after the reading and in the block in progress up to the withdrawal (`LeftAloneBefore`),
and inside what the withdrawal tried (`LeftAloneInside`).

The step in the middle is integrity's second conclusion: wherever a call of the span starts,
whoever may act on the position could at the reading. So a call by an account that may act where
it starts is a call by one of the reading's accounts, and `KeptBy` says it leaves the position
the same, which is more than `Keeps` asks.

The statement, part by part:

1. `UnderManagerForks`. Read, for the blocks so far.
2. `ReadAtBlockEnds`: the two contracts fresh, and the position at the end of block `readAt`.
   Read.
3. `read` is the world at the end of block `readAt`.
4. `Sends`: the owner sends the withdrawal as the next transaction of the block in progress.
   Chosen. It is needed for the inside of the withdrawal: the position manager's own code, run
   for the owner's request, lets nobody in.
5. `IsRun`: `execution` is the run of that transaction's call.
6. `KeptThroughout`: integrity's conduct premise, over the span. Conduct.
7. `NoCallFromZeroThroughout`. Virtually certain.
8. `SpanSlotsApart`: the hash premises over the span. Virtually certain.
9. Then `LeftAloneBefore` and `LeftAloneInside`.

For the blocks after the reading this follows from `v4_position_kept_headline` as it stands. For
the block in progress and the inside of the withdrawal it needs integrity's argument carried
there: integrity's statement reads completed blocks only.

**Statement only.** -/
def v4_kept_gives_left_alone : Prop :=
  ∀ -- Any gas figure: the lemma does not depend on it.
    (gasFigure : Lp.GasFigure)
    -- The chain so far, and three blocks of it, as in the withdrawal statement.
    (hist : History) (freshAt posmFreshAt readAt : Nat)
    -- What the owner read of the position, and what she asks for.
    (held : Holding) (ask : Ask)
    -- The block the withdrawal lands in, her transaction, and the run of its call.
    (landing : BlockInProgress hist) (tx : Jaune.Transaction) (admitted : Transaction.Admitted)
    (execution : TopLevel.Execution)
    -- The world the position is read in.
    (read : World),
    UnderManagerForks hist → ReadAtBlockEnds hist freshAt posmFreshAt readAt held →
    AtBlockEnd hist readAt read →
    Sends gasFigure landing tx admitted held ask → IsRun landing tx admitted execution →
    KeptThroughout hist readAt landing execution read held.t →
    NoCallFromZeroThroughout hist readAt landing execution →
    SpanSlotsApart hist readAt landing execution held read →
    LeftAloneBefore hist readAt landing held.t ∧ LeftAloneInside held.t (attempt execution)

end Blanc.V4.Headline

/-! ## Checks of the constants the bytes fix -/

namespace Blanc.V4.Headline

open Blanc.Chain Blanc.V4

-- Each selector against its ABI derivation (`scripts/keccak.py`'s `selector` gives the same
-- word), and in the certified runtime's dispatcher (`PUSH4` at the byte named).
#guard selApprove = 0x095ea7b3
#guard (Posm.code.toList.drop 95).take 5 = 0x63 :: (wordOf selApprove).drop 28
#guard selPermit = 0x0f5730f1
#guard (Posm.code.toList.drop 106).take 5 = 0x63 :: (wordOf selPermit).drop 28
#guard selTransferFrom = 0x23b872dd
#guard (Posm.code.toList.drop 150).take 5 = 0x63 :: (wordOf selTransferFrom).drop 28
#guard selSubscribe = 0x2b9261de
#guard (Posm.code.toList.drop 172).take 5 = 0x63 :: (wordOf selSubscribe).drop 28
#guard selPermitForAll = 0x3aea60f0
#guard (Posm.code.toList.drop 194).take 5 = 0x63 :: (wordOf selPermitForAll).drop 28
#guard selSafeTransferFrom = 0x42842e0e
#guard (Posm.code.toList.drop 205).take 5 = 0x63 :: (wordOf selSafeTransferFrom).drop 28
#guard selSetApprovalForAll = 0xa22cb465
#guard (Posm.code.toList.drop 359).take 5 = 0x63 :: (wordOf selSetApprovalForAll).drop 28
#guard selUnsubscribe = 0xad0b27fb
#guard (Posm.code.toList.drop 381).take 5 = 0x63 :: (wordOf selUnsubscribe).drop 28
#guard selSafeTransferFromData = 0xb88d4fde
#guard (Posm.code.toList.drop 392).take 5 = 0x63 :: (wordOf selSafeTransferFromData).drop 28
#guard selModifyLiquidities = 0xdd46508f
#guard (Posm.code.toList.drop 436).take 5 = 0x63 :: (wordOf selModifyLiquidities).drop 28

-- The request that runs the withdrawal's two actions is the removal call.
#guard actionsRequest (.unlocking noDeadline)
    [⟨0x01, Lp.decreaseParams 7 1000⟩, ⟨0x11, Lp.takePairParams 0 0x7070 0xabc⟩] =
  removalCall ⟨0, 0x7070, 0, TickIndex.ofInt 0, 0⟩ 7 1000 0xabc noDeadline

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_conduct_gives_kept
#assert_surface_clean Blanc.V4.Headline.v4_conduct_gives_left_alone
#assert_surface_clean Blanc.V4.Headline.v4_conduct_gives_undisturbed
#assert_surface_clean Blanc.V4.Headline.v4_kept_gives_left_alone

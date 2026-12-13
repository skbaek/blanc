import Blanc.Composition.Uniswap.V4.Headline.IntegrityAdditions
import Blanc.Uniswap.V4.Headline.FeesOwed
import Blanc.Composition.Uniswap.V4.Headline.WithdrawalTx
import Blanc.Composition.Uniswap.V4.Headline.WithdrawalCall

/-!
# Uniswap v4: the one conduct premise of the provider's statements

**Statements**, drafted on 2026-12-10 for the user's review, after the second review of that day
(points 2, 3 and 8). Nothing here is approved, except that on 2026-12-11 the user approved
finding 7: parts 1 and 2 of the one premise count only requests that succeeded. All four lemmas of
section 4 are proved (`v4_conduct_gives_kept_proved`, `Proof/ConductGivesKept.lean`;
`v4_conduct_gives_kept_throughout_proved`, `Proof/ConductGivesKeptThroughout.lean`;
`v4_conduct_gives_kept_inside_proved`, `Proof/ConductGivesKeptInside.lean`; and
`v4_conduct_gives_undisturbed_proved`, `Proof/ConductGivesUndisturbed.lean`), and so is the step
beside them from `KeptThroughout` to `KeptAsReadThroughout`. The lemma of section 5 is proved: it
is a step of logic from a conclusion to a premise, and no active statement uses it any more.

## Why this file

Three statements for a provider each ask conduct of the provider's own side, and each asked it
by outcome:

* integrity (`v4_position_kept_headline`) asks `KeptBy`: each call of the owner's side leaves the
  position the same and lets nobody in;
* withdrawal (`v4_withdraws_headline`, deleted on 2026-12-12) asked `KeptAsReadThroughout` (from
  2026-12-11; before, the weaker `LeftAlone`): integrity's `KeptBy`, over the span from the reading
  through the withdrawal. The pays form (`v4_withdrawal_pays_headline`) that replaced it asks the one
  premise below and gets integrity's `KeptBy` over that span from it;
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
2. **Four lemmas** (section 4): that premise gives each statement's own conduct premise,
   over the span that statement reads: `v4_conduct_gives_kept` (integrity's `KeptAfter`),
   `v4_conduct_gives_kept_throughout` (integrity's `KeptThroughout` over the withdrawal's span,
   which gives the deleted withdrawal statement's `KeptAsReadThroughout` by
   `keptAsReadThroughout_of_keptThroughout`, proved, and which the pays proof uses directly), and `v4_conduct_gives_undisturbed`. A
   fourth, `v4_conduct_gives_kept_inside` (stated and proved 2026-12-11), gives the call statement's
   `KeptAsReadInside` from the same premise over what outside code did inside a withdrawal call. On
   2026-12-11 the second replaced `v4_conduct_gives_left_alone`, which concluded
   `LeftAloneThroughout`, a premise the withdrawal statement no longer asks; and the zero-address
   premise of the first and third now runs from the reading, as `KeptAfter`'s does.
3. **A lemma from integrity's conclusion to the old conduct premises** (section 5,
   `v4_kept_gives_left_alone`): integrity's conclusion, read up to the withdrawal and inside it
   (the conclusion of `v4_position_kept_throughout`, `Headline/Integrity.lean`), gives
   `LeftAloneBefore` and `LeftAloneInside` exactly. It takes nothing else, and it is proved. It
   serves no headline now: since 2026-12-11 the withdrawal statement asks `KeptAsReadThroughout`,
   which the second lemma of section 4 gives, and the call statement asks `KeptAsReadInside`.
   Only the parked Safe statement (`Headline/WithdrawalVia.lean`) still asks them
   (`LeftAloneBefore`, and `LeftAloneInside` through `UntouchedInside`).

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
* **A request that fails is not counted** (finding 7, approved 2026-12-11): parts 1 and 2 ask
  only of a request that succeeded, since nothing a failed request did is kept. Part 3 counts only
  a permit the position manager accepted, which is a call that succeeded. The premise is read where
  each statement reads its own: over what was kept, and, for the call statement, over what outside
  code tried inside the withdrawal call, where a failed request is listed but still not counted.
* **The signature part reads what the position manager accepted**, since a signature shows only
  when it is used. It counts a permit for this position and a permit-for-all for its owner, and no
  other signature. Integrity's own premise (`NoPermitAccepted`, `Headline/Integrity.lean`) was
  narrowed on 2026-12-10 to count the same two, by the same definition (`PermitAccepted`). So the
  one premise gives integrity's signature premise as it is written
  (`noPermitAccepted_of_ownersSideSendsNothing`, proved), and `v4_conduct_gives_kept` concludes
  the whole of integrity's conduct premise (`KeptAfter`).
* **The premise allows no top-up and no fee collection.** `Keeps` allows both and `Undisturbed`
  allows neither; the one premise sides with `Undisturbed`.

## How integrity reaches the withdrawal

Integrity's headline reads completed blocks. The withdrawal's conduct premise
(`KeptAsReadThroughout`, since 2026-12-11) also reads the block in progress and what outside code
does inside the withdrawal: it is integrity's own conduct premise (`KeptThroughout`) over that
longer span, for the world at the reading (`keptAsReadThroughout_of_keptThroughout`). So the
withdrawal needs integrity's premise, not its conclusion, and the one premise gives it by
`v4_conduct_gives_kept_throughout` (proved, `Proof/ConductGivesKeptThroughout.lean`). Integrity's
companion (`v4_position_kept_throughout`), which reads integrity's conclusion over the span, and the
lemma of section 5 from that conclusion, serve no active statement now.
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

/-- **The action is about position `t`**, as far as its bytes show. An action that only settles
is about no position, and neither is a minting (`MINT_POSITION`, `0x02`;
`MINT_POSITION_FROM_DELTAS`, `0x05`), which makes a position with a new number. Any other action
is about the position whose number is the first word of its parameters; one whose parameters are
shorter than a word is counted as about every position. -/
def _root_.Blanc.V4.PosmAction.About (a : PosmAction) (t : U256) : Prop :=
  ¬ a.Settles ∧ a.code ≠ 0x02 ∧ a.code ≠ 0x05 ∧
    (a.params.length < 32 ∨ a.params.take 32 = t.toBytes)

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

/-! ## 2. The one conduct premise -/

/-- **The owner's side sends nothing about position `t`, and gives nobody leave to act on it**,
in what code did. The owner's side is the accounts that may act on `t` in state `read`: its owner
there, the address approved for it there, the operators of its owner there. Of every call to the
position manager:

1. if one of the owner's side sent it and it succeeded, its data does not name `t`
   (`NamesPosition`): no transfer, no liquidity action, no change of subscriber, and no approval
   of `t`;
2. if the owner sent it and it succeeded, it names no operator (`SetsOperator`);
3. it is not a permit for `t`, or a permit-for-all for the owner, that the position manager
   accepted (`PermitAccepted`, `Headline/Integrity.lean`), whoever sent it. This part is
   integrity's own signature premise (`NoPermitAccepted`).

How it is settled: conduct. Parts 1 and 2 are what the accounts send, and each of them can read
it off its own calls. Part 3 is what the owner signs: an owner who signs no permit for `t` and no
permit-for-all makes it true. (That nobody else can produce the owner's signature is virtually
certain.) Whether a given account is one of the owner's side is read (`ownerOf`, `getApproved`,
`isApprovedForAll`).

Requests about other positions, mintings, settling actions, and anything sent to other contracts
are free. A request that fails is not counted in parts 1 and 2: nothing it did is kept. -/
def OwnersSideSendsNothingAt (read : State) (t : U256) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    Lp.RunsPosm made.message.context →
    (succeeded made.result = true → Lp.ApprovedOrOwnerAt read (sentBy made) t →
        ¬ NamesPosition t made.message.context.calldata) ∧
      (succeeded made.result = true → sentBy made = Lp.ownerAt read t →
        ¬ SetsOperator made.message.context.calldata) ∧
      ¬ PermitAccepted (Lp.ownerAt read t) t made

/-- The owner's side sends nothing about the position, with its authority read in an execution
world. -/
def OwnersSideSendsNothing (read : World) (t : U256) (items : List Item) : Prop :=
  OwnersSideSendsNothingAt read.state t items

/-- **The signature part of the one premise is integrity's signature premise**, as it is written:
if the owner's side sends nothing about position `t`, the position manager accepts no permit for
`t` and no permit-for-all for its owner. -/
theorem noPermitAccepted_of_ownersSideSendsNothing {read : World} {t : U256} {items : List Item}
    (quiet : OwnersSideSendsNothing read t items) :
    NoPermitAccepted (Lp.owner read t) t items := by
  intro made inside after seen accepted
  have toPosm : Lp.RunsPosm made.message.context := by
    unfold PermitAccepted at accepted
    exact accepted.1
  exact (quiet made inside after seen toPosm).2.2 accepted

/-- **In every block after `readAt`, the owner's side sends nothing about position `t`.** The span
integrity and the summed fee statement read. -/
def OwnersSideQuietAfterAt (hist : History) (readAt : Nat) (read : State) (t : U256) : Prop :=
  ∀ blk ∈ hist.runs.drop (readAt + 1), OwnersSideSendsNothingAt read t (blockDid blk)

/-- The owner's side sends nothing after the reading, with its authority read in an execution
world. -/
def OwnersSideQuietAfter (hist : History) (readAt : Nat) (read : World) (t : U256) : Prop :=
  OwnersSideQuietAfterAt hist readAt read.state t

/-! ## 3. The span the withdrawal's conduct premises read

The span is `OverWithdrawalSpan` (`Headline/Integrity.lean`): what each block after the reading
did, what the block in progress did before the transaction, and what outside code did inside each
call the two contracts made in what the transaction tried. The withdrawal statement's conduct
premise (`KeptAsReadThroughout`) is integrity's `KeptBy` and `NoPermitAccepted` over exactly that
span (`KeptThroughout`); its earlier one was `LeftAlone` over the same span
(`leftAloneThroughout_iff_overWithdrawalSpan`). -/

/-- **From the reading to the withdrawal and inside it, the owner's side sends nothing about
position `t`.** How it is settled: conduct, as `OwnersSideSendsNothing` says. The withdrawal
itself is not in the span, so sending it does not break this. -/
def OwnersSideQuietThroughoutAt (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (read : State) (t : U256) : Prop :=
  OverWithdrawalSpan hist readAt landing execution (OwnersSideSendsNothingAt read t)

/-- The owner's side sends nothing about the position over the span, with its authority read in
an execution world. -/
def OwnersSideQuietThroughout (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (read : World) (t : U256) : Prop :=
  OwnersSideQuietThroughoutAt hist readAt landing execution read.state t

/-! ## 4. The one premise gives each statement's own -/

/-- **The one conduct premise gives integrity's, all of it.** If, in every block after the reading,
the owner's side sends nothing about the position, then integrity's conduct premise holds as
`v4_position_kept_headline` writes it (`KeptAfter`): in every such block the accounts that may act
on the position at the reading leave it alone and let nobody in, at the ends of their calls and
inside them (`KeptBy`); the position manager accepts no permit for the position and no
permit-for-all for its owner (`NoPermitAccepted`); and no call comes from the zero address.

The statement, part by part:

1. `UnderManagerForks`. Read, for the blocks so far.
2. `ContractsInPlaceBy`: the two contracts are in place by the end of block `readAt`. Read.
3. The indexed block-end state has an owner for the position and a nonzero tick spacing for
   its pool key. Read.
4. `OwnersSideQuietAfter`: afterwards the owner's side sends nothing about the position. Conduct.
5. No call reaches the position manager from the zero address after block `readAt`. Virtually
   certain.
6. `PositionSlotsApart`: the hash premise of the position. Virtually certain.
7. `CallersSlotsApart`: the hash premise for whoever calls the position manager afterwards.
   Virtually certain.
8. Then `KeptAfter`: part 4 of `v4_position_kept_headline`, as written there.

Of the three parts of `KeptAfter`, the second is part 3 of the one premise
(`noPermitAccepted_of_ownersSideSendsNothing`) and the third is premise 5 itself. (Until
2026-12-11 premise 5 ran from block `posmFreshAt`; `KeptAfter`'s zero-address part runs from
`readAt`, so it asked more than is needed.) The first, `KeptBy`, is where the work is. Premises 1
to 3 and 5 to 7 are integrity's own, and they are needed for it: `KeptBy` speaks of a call as a
whole, and other accounts' calls run inside it. That those cannot change the position or let
anybody in is integrity's argument, but for one kind: inside a request of the owner's side, the
manager calls the position manager back (`unlockCallback`) while the owner's side holds the lock,
so the position manager's check passes there, and that the actions it runs leave the position alone
is this lemma's argument, not integrity's.

With this lemma a reader of `v4_position_kept_headline` needs no conduct premise but the one
about what the owner's side sends.

**Proved** (2026-12-11): `v4_conduct_gives_kept_proved`, `Proof/ConductGivesKept.lean`. -/
def v4_conduct_gives_kept : Prop :=
  ∀ -- The chain, with whatever blocks come after the reading.
    (hist : History)
    -- Three blocks of it: the two at whose ends the manager and the position manager are read
    -- fresh, and the one at whose end the owner reads the position.
    (freshAt posmFreshAt readAt : Nat)
    (t : U256) (inHist : readAt < hist.runs.length),
    let read := hist.runs[readAt].post.state
    UnderManagerForks hist → ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    (Lp.ownerAt read t ≠ 0 ∧ (Lp.poolKeyAt read t).tickSpacing.val ≠ 0) →
    OwnersSideQuietAfterAt hist readAt read t →
    (∀ blk ∈ hist.runs.drop (readAt + 1), NoCallFromZero (blockDid blk)) →
    WithdrawalSlotsApartState hist read t (Lp.ownerAt read t) [] →
    CallersSlotsApartState hist readAt read t →
    KeptAfter hist readAt t read

/-- **The one conduct premise gives the withdrawal's.** If the owner's side sends nothing about
the position from the reading to the withdrawal and inside it, then integrity's conduct premise
holds over that span (`KeptThroughout`): every call to the position manager by an account that may
act on the position at the reading leaves it exactly as read and lets nobody in, at its end and
inside it (`KeptBy`), and the position manager accepts no permit for the position and no
permit-for-all for its owner (`NoPermitAccepted`). For the world at the reading this is the
conduct premise of the withdrawal statement (`v4_withdraws_headline`, deleted on 2026-12-12),
`KeptAsReadThroughout`: `keptAsReadThroughout_of_keptThroughout`, below.

The statement, part by part:

1. `UnderManagerForks`. Read, for the blocks so far.
2. `ReadAtBlockEnds`: the two contracts fresh, and the position at the end of block `readAt`.
   Read.
3. `read` names the state at the end of block `readAt`.
4. `Sends`: the owner sends the withdrawal as the next transaction of the block in progress.
   Chosen.
5. `IsRun`: `execution` is the run of that transaction's call.
6. `OwnersSideQuietThroughoutAt`: over the span, the owner's side sends nothing about the position.
   Conduct.
7. `NoCallFromZeroThroughout`, from the reading on. Virtually certain.
8. `SpanSlotsApart`: the hash premises over the span. Virtually certain.
9. Then `KeptThroughout`.

These are the premises of `v4_position_kept_throughout` with its conduct premise replaced by the
one premise. Parts 1, 2 and 7, the first half of 8 (`SlotsApartAsRead`, in `CertainThroughout`)
and its second half for `read` (`CallersApartThroughout`) are premises of the withdrawal statement
itself; parts 4 and 5 are what it supplies for its determined transaction (`Lp.sends_of_sendsWith`,
`Proof/WithdrawalTxAdmitted.lean`, proved, and the run it gives).

Parts 4 and 5 are needed, though the conclusion speaks of neither the transaction nor the gas
figure. Without `IsRun` the run `execution` could start from any world, and in one where the
manager's address holds other code, a request of the owner's side about another position could be
called back with actions about this one, under the owner's lock, which the position manager's
check lets through. Without `Sends` the transaction could carry authorizations that no proof can
refuse without a further hash premise, and inside the withdrawal the proof reads the lock the
owner's own request holds. The gas figure is any; nothing depends on it.

`LeftAloneThroughout`, the withdrawal statement's conduct premise before 2026-12-11, does not
follow from `KeptThroughout` alone (`KeptBy` speaks of the accounts that may act at the reading,
`LeftAlone` of those that may act where each call starts), but it follows with the same premises:
`v4_position_kept_throughout` gives `ClosedAndSameThroughout`, and `v4_kept_gives_left_alone`
(section 5, proved) turns that into `LeftAloneThroughout`'s two parts.

**Proved** (2026-12-11): `v4_conduct_gives_kept_throughout_proved`,
`Proof/ConductGivesKeptThroughout.lean`. -/
def v4_conduct_gives_kept_throughout : Prop :=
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
    OwnersSideQuietThroughoutAt hist readAt landing execution read held.t →
    NoCallFromZeroThroughout hist readAt landing execution →
    SpanSlotsApartAt hist readAt landing execution held read →
    KeptThroughoutAt hist readAt landing execution read held.t

/-- **Integrity's conduct premise over the span, at the indexed reading, is the withdrawal
statement's** (`KeptAsReadThroughout`). -/
theorem keptAsReadThroughout_of_keptThroughout {hist : History} {readAt : Nat}
    {landing : BlockInProgress hist} {execution : TopLevel.Execution} {held : Holding}
    {read : World} (atRead : AtBlockEnd hist readAt read)
    (kept : KeptThroughout hist readAt landing execution read held.t) :
    KeptAsReadThroughout hist readAt landing execution held := by
  intro inHist
  obtain ⟨_, readEq⟩ := atRead
  rw [readEq] at kept
  exact kept

/-- **The one conduct premise gives the call statement's** (the call-rooted form of
`v4_conduct_gives_kept_throughout`). If, in what outside code did inside a withdrawal call, the
owner's side, as it stands where the call starts, sends nothing about the position, then the call
statement's conduct premise holds (`KeptAsReadInside`, part 5 of `v4_withdraws_in_call_headline`):
there, every call to the position manager by an account that may act on the position where the
call starts leaves it as it was there and lets nobody in (`KeptBy`), and the position manager
accepts no permit for it and no permit-for-all for its owner (`NoPermitAccepted`).

The statement, part by part:

1. `ReadForCall` covers the forks of the history and both contracts in place. For a subscribed
   position the manager must have been deployed no later than the position manager. Read.
2. `TriedInNext`: `c` is a call tried in the next transaction of a block in progress.
3. `Asks`: it carries the withdrawal request for the ask. Chosen, by the caller.
4. `ReadyAt`: where it starts the position is as read, its sender owns it, and both contracts are
   at rest. The caller.
5. Over what outside code did inside the call (`InsideOutsideCode`), the owner's side sends nothing
   about the position (`OwnersSideSendsNothing`, read in the world where the call starts).
   Conduct.
6. `CertainInside` covers calls from address zero and the hash premises over the call's hash
   list. Subscribed positions also require `ZeroCodelessToCall` and `NoStepFromZero c.before`.
   Virtually certain.
7. Then `KeptAsReadInside`.

These are the call statement's own premises, with its conduct premise replaced by the one premise,
as `v4_conduct_gives_kept_throughout` takes the transaction statement's. Parts 2 to 4 play the
part of `Sends` and `IsRun` there: they fix the call, its request and the locks where it starts,
so that inside a request of the owner's side the manager's call back runs only the request's
actions.

**Proved** (2026-12-11): `v4_conduct_gives_kept_inside_proved`,
`Proof/ConductGivesKeptInside.lean`. -/
def v4_conduct_gives_kept_inside : Prop :=
  ∀ -- Any gas figure: `Asks` names one, and nothing here depends on which.
    (gasFigure : Lp.GasFigure)
    -- The chain so far, and the two blocks at whose ends the contracts are read fresh.
    (hist : History) (freshAt posmFreshAt : Nat)
    -- The position as read where the call starts, what is asked for, and the call depth.
    (held : Holding) (ask : Ask) (depth : Nat)
    -- The block in progress, its next transaction, and the run of that transaction's call.
    (landing : BlockInProgress hist) (tx : Jaune.Transaction) (admitted : Transaction.Admitted)
    (execution : TopLevel.Execution)
    -- The call, with what the transaction had done before it.
    (c : CallTried),
    ReadForCall hist freshAt posmFreshAt held →
    TriedInNext landing tx admitted execution c →
    Asks gasFigure held ask depth c.made.call →
    ReadyAt c held (sentBy c.made.call) →
    InsideOutsideCode c.made.attempt (OwnersSideSendsNothingAt c.made.call.start.state held.t) →
    CertainInside hist posmFreshAt landing held c →
    KeptAsReadInside hist c.made.call.start held.t (callHashed landing c) c.made.attempt

/-- **The one conduct premise gives the summed fee statement's.** If, in every block after the
reading, the owner's side sends nothing about the position, then no liquidity call on the
position takes effect at any moment of its pool after the reading (`Undisturbed`, part 6 of
`v4_fees_accrue_undisturbed`), however many moments are counted.

The statement, part by part:

1. to 7. As in `v4_conduct_gives_kept`: premise 5, no call from the zero address, runs from block
   `readAt` on.
8. Then, among the moments of the position's pool from the end of block `freshAt`, none of the
   `count` moments from the end of block `readAt` is a liquidity call on the position as the
   manager's books name it (`Lp.position`: the position manager as owner, the position's number
   as salt).

A reader who wants a moment in a given block takes the history up to that block.

**Proved** (2026-12-11): `v4_conduct_gives_undisturbed_proved`,
`Proof/ConductGivesUndisturbed.lean`. -/
def v4_conduct_gives_undisturbed : Prop :=
  ∀ -- The chain, with whatever blocks come after the reading.
    (hist : History)
    -- Three blocks of it, as in `v4_conduct_gives_kept`.
    (freshAt posmFreshAt readAt : Nat)
    (t : U256) (inHist : readAt < hist.runs.length),
    let read := hist.runs[readAt].post.state
    UnderManagerForks hist → ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    (Lp.ownerAt read t ≠ 0 ∧ (Lp.poolKeyAt read t).tickSpacing.val ≠ 0) →
    OwnersSideQuietAfterAt hist readAt read t →
    (∀ blk ∈ hist.runs.drop (readAt + 1), NoCallFromZero (blockDid blk)) →
    WithdrawalSlotsApartState hist read t (Lp.ownerAt read t) [] →
    CallersSlotsApartState hist readAt read t →
    -- The position in the manager's books, the moments of its pool, and the place among them of
    -- the end of block `readAt`, as the summed fee statement names them.
    let position := Lp.positionAt read t
    let moments := momentsOnPool hist position.key freshAt
    let place := blockEndPlace hist position.key freshAt readAt
    ∀ count : Nat, Undisturbed moments position place count

/-! ## 5. Integrity gives the withdrawal's old conduct premises -/

/-- **Integrity's conclusion gives the withdrawal statement's two old conduct premises exactly.**
It serves no headline now: the withdrawal statement asks `KeptAsReadThroughout` since 2026-12-11
(given by `v4_conduct_gives_kept_throughout`, section 4) and the call statement `KeptAsReadInside`;
only the parked Safe statement (`Headline/WithdrawalVia.lean`) still asks them (`LeftAloneBefore`,
and `LeftAloneInside` through `UntouchedInside`).

If position `t` stays as read and closed from the reading to the withdrawal and inside it
(`ClosedAndSameThroughout`, the conclusion of `v4_position_kept_throughout`), then nobody who may
act on the position when their call starts touches it: in every block after the reading and in
the block in progress up to the withdrawal (`LeftAloneBefore`), and inside what the withdrawal
tried (`LeftAloneInside`).

The statement, part by part:

1. `ClosedAndSameThroughout`: integrity's conclusion, over the withdrawal's span.
2. Then `LeftAloneBefore` and `LeftAloneInside`, as `v4_withdraws_headline` (deleted on
   2026-12-12) wrote them before 2026-12-11.

It takes nothing else: no conduct premise, no hash premise, and no fact about the transaction. The
history, the block in progress and the transaction's run are those the conclusion in part 1 is
about, whatever they are. The facts that tie them to a withdrawal (`Sends`, `IsRun`) are premises
of `v4_position_kept_throughout`, which is where the conclusion comes from.

The step is short. Of every call those premises ask about, a call to the position
manager by an account that may act on the position where the call starts, part 4 of the
conclusion says it leaves the position the same (`SamePosition`). They ask less
(`Keeps`): the same owner, liquidity no lower, a subscriber exactly if there was one.

Proved below (`v4_kept_gives_left_alone_proved`). -/
def v4_kept_gives_left_alone : Prop :=
  ∀ -- The chain so far, and the block at whose end the position is read.
    (hist : History) (readAt : Nat)
    -- The block the withdrawal lands in, and the run of the withdrawal's call.
    (landing : BlockInProgress hist) (execution : TopLevel.Execution)
    (read : State) (t : U256),
    ClosedAndSameThroughoutAt hist readAt landing execution read t →
    LeftAloneBefore hist readAt landing t ∧ LeftAloneInside t (attempt execution)

/-- The joining lemma holds. Only part 4 of integrity's conclusion is used. -/
theorem v4_kept_gives_left_alone_proved : v4_kept_gives_left_alone := by
  unfold v4_kept_gives_left_alone
  intro hist readAt landing execution read t closed
  unfold ClosedAndSameThroughoutAt OverWithdrawalSpan at closed
  unfold LeftAloneBefore LeftAloneInside
  have same := closed.2.2.2
  exact And.intro
    (And.intro (fun blk later => leftAlone_of_leftTheSame (same.1 blk later))
      (leftAlone_of_leftTheSame same.2.1))
    (fun c own outside => leftAlone_of_leftTheSame (same.2.2 c own outside))

end Blanc.V4.Headline

/-! ## Checks of the constants the bytes fix -/

namespace Blanc.V4.Headline

open Blanc.Chain Blanc.V4

-- Each selector against its ABI derivation (`scripts/keccak.py`'s `selector` gives the same
-- word), and in the certified runtime's dispatcher (`PUSH4` at the byte named). The two permit
-- selectors are checked in `Headline/Integrity.lean`, which defines them.
#guard selApprove = 0x095ea7b3
#guard (Posm.code.toList.drop 95).take 5 = 0x63 :: (wordOf selApprove).drop 28
#guard selTransferFrom = 0x23b872dd
#guard (Posm.code.toList.drop 150).take 5 = 0x63 :: (wordOf selTransferFrom).drop 28
#guard selSubscribe = 0x2b9261de
#guard (Posm.code.toList.drop 172).take 5 = 0x63 :: (wordOf selSubscribe).drop 28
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
#assert_surface_clean Blanc.V4.Headline.v4_conduct_gives_kept_throughout
#assert_surface_clean Blanc.V4.Headline.v4_conduct_gives_kept_inside
#assert_surface_clean Blanc.V4.Headline.v4_conduct_gives_undisturbed
#assert_surface_clean Blanc.V4.Headline.v4_kept_gives_left_alone

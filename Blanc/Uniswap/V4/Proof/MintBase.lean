import Blanc.Uniswap.V4.Headline.ManagerEmptyForPosm
import Blanc.Uniswap.V4.Proof.AddsAsAsked
import Blanc.Uniswap.V4.Proof.FeesOwedProof
import Blanc.Uniswap.V4.Proof.FeesAccrueUndisturbed

/-!
# The mint's base case: the position a mint asks for is empty where its call reads the pool

Goal `blanc-uniswap-line-v1`, the additions assembly's `UnmintedEmpty` (`Proof/AddsAsAsked.lean`),
from the state premise the user approved on 2026-12-11 (`ManagerEmptyForPosmAt`,
`Headline/ManagerEmptyForPosm.lean`): at the end of block `posmFreshAt` the manager holds no
liquidity under the position manager's address.

`UnmintedEmptyFrom` is `UnmintedEmpty` with that premise inserted after `ContractsInPlaceBy`, and
three facts the assembly holds where it uses `UnmintedEmpty` added at the end: the liquidity call
names the position asked for, the headline's hash premise for the new token, and the token's record
where the request returns.

**The manager's side is the fee statement's.** `v4_fees_owed_headline` (proved,
`v4_fees_owed_headline_native`) says that at every moment of a pool from the end of block `freshAt`
(the end of a block, or an operation where it reads the pool) a position's liquidity is the sum of
what its own liquidity calls before that moment asked for (`replayedLiquidity`). The mint's
liquidity call is such a moment, and the world it reads the pool in is `readsPoolIn`, so the
before-hook stretch and everything any other account does to the manager are covered there. So:

* at the end of block `posmFreshAt` the replayed liquidity of a position of the position manager is
  zero: by the premise, where that block's end is a moment (`freshAt ≤ posmFreshAt`); and because
  nothing precedes the first moment otherwise (`replayed_base_zero`);
* from there to the mint's call it stays zero if no liquidity call on the position lies in between
  (`replayed_zero_of_undisturbed`, the fee statement's `Undisturbed`).

**What is left is the position manager's conduct**, `MintWindowUndisturbed`: no liquidity call on
the position the mint asks for (the key and range named, owned by the position manager, salt the
next number where the request starts) lies among the pool's moments from the end of block
`posmFreshAt` up to the mint's own call. It speaks of the calls the position manager sends and of
nothing in the manager's storage. See its docstring for what proves it and what it needs.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## 1. The replayed liquidity, from a base to a later moment -/

/-- **Undisturbed from a place whose replayed liquidity is zero, it stays zero**: if the liquidity
replayed for `y` at place `base` is zero, the place `base + count` is among the moments, and no
liquidity call on `y` lies among the `count` moments from `base`, the liquidity replayed at
`base + count` is zero. -/
theorem replayed_zero_of_undisturbed {moments : List Moment} {y : Pos} {base : Nat}
    (start : replayedLiquidity moments y base = 0) :
    ∀ count : Nat, base + count < moments.length → Undisturbed moments y base count →
      replayedLiquidity moments y (base + count) = 0
  | 0, _, _ => start
  | count + 1, inList, quiet => by
    have lt : base + count < moments.length := by omega
    have at_ : moments[base + count]? = some moments[base + count] := List.getElem?_eq_getElem lt
    rw [← Nat.add_assoc, replayedLiquidity_succ_of_quiet moments y (base + count) _ at_
      (fun op isOp => quiet (base + count) op (by omega) (by omega) (by rw [at_, isOp]))]
    exact replayed_zero_of_undisturbed start count lt
      (fun between op le lt' => quiet between op le (by omega))

/-- **At the end of block `posmFreshAt`, nothing is replayed for a position of the position
manager**, among the moments of its pool from the end of block `freshAt`. Where that block's end is
a moment (`freshAt ≤ posmFreshAt`), the fee statement's first part makes the replayed liquidity the
liquidity there, which the premise makes zero. Otherwise its place is the first, before which
nothing is replayed. -/
theorem replayed_base_zero {hist : History} (forks : UnderManagerForks hist) {freshAt posmFreshAt : Nat}
    (fresh : FreshAtBlockEnd hist freshAt) (empty : ManagerEmptyForPosmAt hist posmFreshAt)
    {key : PoolKey} {lo hi : TickIndex} {salt : U256}
    (noCollision : NoSlotCollision hist (Pos.mk key Posm.addr lo hi salt).readPre.toFinset) :
    replayedLiquidity (momentsOnPool hist key freshAt) ⟨key, Posm.addr, lo, hi, salt⟩
      (blockEndPlace hist key freshAt posmFreshAt) = 0 := by
  obtain ⟨inHist, zero⟩ := empty
  by_cases le : freshAt ≤ posmFreshAt
  · obtain ⟨liquidity, -, -⟩ :=
      v4_fees_owed_headline_native hist forks ⟨key, Posm.addr, lo, hi, salt⟩ .token0 freshAt fresh noCollision
    have atBase := liquidity _ _ (momentsOnPool_blockEndPlace hist key freshAt posmFreshAt le inHist)
    rw [← atBase]
    change ((positionLiquidity (stateWorld hist.runs[posmFreshAt].post.state)
      ⟨key, Posm.addr, lo, hi, salt⟩ : Nat) : Int) = 0
    rw [zero key lo hi salt, Nat.cast_zero]
  · have first : blockEndPlace hist key freshAt posmFreshAt = 0 := by
      unfold blockEndPlace
      rw [show posmFreshAt - freshAt = 0 by omega, List.take_zero, List.map_nil, List.sum_nil]
    rw [first]
    unfold replayedLiquidity
    rw [List.take_zero, List.map_nil, List.sum_nil]

/-! ## 2. The position manager's conduct, and the consumer form -/

/-- **No liquidity call on the position a mint asks for, from the end of block `posmFreshAt` up to
the mint's own call**, for a mint request, its action frame and its liquidity call as in
`UnmintedEmpty`, the call naming the position asked for: the mint's liquidity call is, for some
`count`, the moment `count` moments after the end of block `posmFreshAt` among the moments of the
pool from the end of block `freshAt`, and no liquidity call on the position asked for (the key and
range named, owned by the position manager, salt `T`, the next number where the request starts)
lies among those `count` moments.

`[antecedent]`: the position manager's conduct over the history, owed by a salt carry of the
position manager's frames from the end of block `posmFreshAt` (in the way
`ConductGivesUndisturbed.saltCarry` observes `NoSaltCall` for an existing token): a liquidity call
on the position is a `modifyLiquidity` the position manager sends with salt `T`, and a frame of
the position manager sends one with salt `t` only after the locker's check for `t` or after `t`
is found to have no owner (`PosmFrameShape.liquidityCalls`, proved). What the carry needs beyond
the proved frame rules is that `T` is never minted or held before the request: the brief's
`salt < nextTokenId` invariant over the history, which needs `nextTokenId` never to wrap (the mint
stores `T + 1` as a word, `MintSlotAt`), or an owner-and-record form of it. Within the request
itself the only liquidity call of the position manager is the mint's (`liquidityCallsIn`). -/
def MintWindowUndisturbed : Prop :=
  ∀ (hist : History) (freshAt posmFreshAt readAt : Nat), UnderManagerForks hist →
    ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    ∀ (entry : Headline.Entry) (pay : Payment) (key : PoolKey) (lo hi : TickIndex) (owner : Address)
      (ask : AddAsk), pay.Settles →
    (actionsRequest entry (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after)).length <
      2 ^ 32 →
    ∀ blk ∈ hist.runs.drop (readAt + 1), ∀ (made : Call) (inside : List Item) (after : World),
    Item.call made inside after ∈ everywhere (blockDid blk) → Lp.RunsPosm made.message.context →
    made.message.context.calldata =
      actionsRequest entry (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after) →
    succeeded made.result = true → sentBy made ≠ 0 →
    ∀ (A : Frame.Run.Node) (i : Nat) (c : RanAt A i), ScopeFrame (blockDid blk) A → PosmFrame A →
    Frame.rawFinished A.exit = true →
    c.childNode.start.context.recipient = manager →
    calldataSelector c.made.message.context.calldata = selModifyLiquidity →
    succeeded c.made.result = true →
    liquidityCallsIn (.call made inside after) = [⟨c.made, did c.child, c.state.world⟩] →
    positionNamed c.made = (Addition.mint key lo hi owner).pos made.start →
    ∃ count : Nat,
      (momentsOnPool hist key freshAt)[blockEndPlace hist key freshAt posmFreshAt + count]? =
          some (.op ⟨c.made, did c.child, c.state.world⟩) ∧
        Undisturbed (momentsOnPool hist key freshAt) ((Addition.mint key lo hi owner).pos made.start)
          (blockEndPlace hist key freshAt posmFreshAt) count

/-- **The position a mint asks for is empty where its liquidity call reads the pool, from the
manager empty under the position manager at the end of block `posmFreshAt`**: `UnmintedEmpty` with
`ManagerEmptyForPosmAt hist posmFreshAt` inserted after `ContractsInPlaceBy`, then no call reaching the
position manager from the zero address in any block after `posmFreshAt` (`NoCallFromZero`, master
decision 2026-12-12: a request from address zero passes the approval check and leaves the reentrancy
lock clear, so it can start inside a burn's manager call), and, at the end, three
facts the assembly holds where it uses `UnmintedEmpty`: the liquidity call names the position asked
for (`positionNamed_addCalldata` of `MintCallNamed`'s bytes), the headline's hash premise for the
new token `T` (`PositionSlotsApart`), and `T`'s record where the request returns is the position
asked for (`MintRequestIsolated` with `MintPostState`). -/
def UnmintedEmptyFrom : Prop :=
  ∀ (hist : History) (freshAt posmFreshAt readAt : Nat), UnderManagerForks hist →
    ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    ManagerEmptyForPosmAt hist posmFreshAt →
    (∀ blk ∈ hist.runs.drop (posmFreshAt + 1), NoCallFromZero (blockDid blk)) →
    ∀ (entry : Headline.Entry) (pay : Payment) (key : PoolKey) (lo hi : TickIndex) (owner : Address)
      (ask : AddAsk), pay.Settles →
    (actionsRequest entry (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after)).length <
      2 ^ 32 →
    ∀ blk ∈ hist.runs.drop (readAt + 1), ∀ (made : Call) (inside : List Item) (after : World),
    Item.call made inside after ∈ everywhere (blockDid blk) → Lp.RunsPosm made.message.context →
    made.message.context.calldata =
      actionsRequest entry (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after) →
    succeeded made.result = true → sentBy made ≠ 0 →
    ∀ (A : Frame.Run.Node) (i : Nat) (c : RanAt A i), ScopeFrame (blockDid blk) A → PosmFrame A →
    Frame.rawFinished A.exit = true →
    c.childNode.start.context.recipient = manager →
    calldataSelector c.made.message.context.calldata = selModifyLiquidity →
    succeeded c.made.result = true →
    liquidityCallsIn (.call made inside after) = [⟨c.made, did c.child, c.state.world⟩] →
    positionNamed c.made = (Addition.mint key lo hi owner).pos made.start →
    PositionSlotsApart hist after (nextPositionNumber made.start)
      (Lp.owner after (nextPositionNumber made.start)) →
    Lp.position after (nextPositionNumber made.start) = (Addition.mint key lo hi owner).pos made.start →
    positionLiquidity (readsPoolIn c.made (did c.child)) ((Addition.mint key lo hi owner).pos made.start) = 0

/-- **The mint's base case** (`UnmintedEmptyFrom`), from the position manager's conduct over the
window (`MintWindowUndisturbed`). The manager's side is the fee statement's first part at the
mint's call (`v4_fees_owed_headline_native`, under the hash premise for the new token's record); the
base is the user-approved premise (`replayed_base_zero`); the window is undisturbed
(`replayed_zero_of_undisturbed`). -/
theorem unmintedEmptyFrom_of (window : MintWindowUndisturbed) : UnmintedEmptyFrom := by
  intro hist freshAt posmFreshAt readAt forks placed empty _noZero entry pay key lo hi owner ask settles short
    blk member made inside after hm posm request kept nonzero A i c scope frame fin toManager sel keptC
    liqEq named apart record
  obtain ⟨count, atCall, quiet⟩ := window hist freshAt posmFreshAt readAt forks placed entry pay key lo hi
    owner ask settles short blk member made inside after hm posm request kept nonzero A i c scope frame
    fin toManager sel keptC liqEq named
  have posEq : (Addition.mint key lo hi owner).pos made.start =
      ⟨key, Posm.addr, lo, hi, nextPositionNumber made.start⟩ := rfl
  rw [posEq] at quiet record ⊢
  have noCollision :
      NoSlotCollision hist (Pos.mk key Posm.addr lo hi (nextPositionNumber made.start)).readPre.toFinset := by
    rw [← record]
    exact noSlotCollision_of_positionSlotsApart apart
  obtain ⟨liquidity, -, -⟩ := v4_fees_owed_headline_native hist forks
    ⟨key, Posm.addr, lo, hi, nextPositionNumber made.start⟩ .token0 freshAt placed.1.1 noCollision
  have base := replayed_base_zero forks placed.1.1 empty noCollision
  have inList : blockEndPlace hist key freshAt posmFreshAt + count <
      (momentsOnPool hist key freshAt).length := (List.getElem?_eq_some_iff.mp atCall).1
  have atRead := liquidity _ _ atCall
  rw [replayed_zero_of_undisturbed base count inList quiet] at atRead
  exact Int.ofNat_eq_zero.mp atRead

end Blanc.V4.Proof

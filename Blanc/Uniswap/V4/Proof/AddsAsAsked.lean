import Blanc.Uniswap.V4.Headline.IntegrityAdditions
import Blanc.Uniswap.V4.Proof.AsAskedManagerMoves

/-!
# The additions assembly (WP6): an addition does what it asks, from its pending pieces

Goal `blanc-uniswap-line-v1`, WP6, the mirror of the removals assembly (`RemovesAsAsked`).
`v4_adds_as_asked_of` proves the approved statement `v4_adds_as_asked_headline`
(`Headline/IntegrityAdditions.lean`) from named antecedents, each a general fact its producer proves
once:

* `LiquidityRoundCalls` (`AsAskedSpine`): a finished action frame makes its liquidity call, kept;
  owed by the handler side's walk of the liquidity round.
* `IncreaseCallNamed`: the increase handler's call to the manager is, byte for byte, the addition
  call for the position its record names where it calls; WSL's `increaseCallNamed`
  (`Proof/LiquidityCallData.lean`), stated here with its exact text.
* `MintCallNamed`: the mint handler's call is the addition call for the position the mint asks for
  in the world its action frame starts in; owed by the handler side (`request_mintCall` with the
  salt from the mint's `nextTokenId` read).
* `RequestKeepsOwner` (`IsolationRequest`): an increase's owner is kept across the request.
* `TokenExistsAtGuard` (`RemovesAsAsked`): the increased token has an owner where its handler
  checks it.
* `MintPostState`: where the mint calls the manager, the record of the new token names the position
  asked for and its owner word holds the owner named; at some node of the frame the token had no
  owner. Owed by the handler side (the mint's value walk).
* `MintRequestIsolated`: across a mint request, the next number, the filed key, the new token's
  record and owner after the mint, the lock's holder, and the manager's words of the position
  change only as the mint and its liquidity call change them. Owed by request isolation.
* `UnmintedEmpty`: the position a mint asks for is empty where the liquidity call reads the pool.
  **Pending the user's decision on the mint premise**; stated in the consumer form.

Proved here, not assumed: the spine (`request_spine`), the request's isolation for an increase
(`request_isolated`), `untouched` (`request_untouched`), the manager-side summary
(`managerSide_adds`), the manager's liquidity accounting (`managerRemovalMoves`, for either sign),
the maxima (`request_slippage`, `slip_addition`, `principal_bound_of_take`,
`principal_bound_mint_noFees_of_take`), and the decoding of the addition call
(`positionNamed_addCalldata`, `liquidityAsked_addCalldata`) and its parameters. `v4_removes_as_asked`
closes the removals assembly with `managerRemovalMoves`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline Blanc.Lift
open SlippageRequest (ParamsLong request_slippage slip_addition)
open Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall (ReplyOf)
open Blanc.Lift.UniswapV4.PositionManager.HandlerSlippage (MaxIn)

/-! ## 1. The named antecedents -/

/-- **The increase handler's call is the addition call for the position its record names.** For a
frame of the position manager holding code where it starts, entered with an increase request's
actions `pay.before ++ ⟨0x00, increaseParams t ask⟩ :: pay.after` (as
`modifyLiquiditiesWithoutUnlock`, or as `unlockCallback` called back with them), whose payment only
settles, with call data shorter than `2^32` bytes, that finished: every spawn of its spine that
selects the manager's `modifyLiquidity` carries exactly `addCalldata (Lp.position w t) ask`, `w`
the world at the spawning node.

`[antecedent]`: proved by the handler side (WSL) as `increaseCallNamed`
(`Proof/LiquidityCallData.lean`, `claude/v4-solvency-headline-draft` 74fab1a89); this text is that
theorem's statement, verbatim. -/
def IncreaseCallNamed : Prop :=
  ∀ (F : Frame.Run.Node) (pay : Payment) (t : U256) (ask : AddAsk),
    PosmFrame F → FrameSized F → (F.start.state.world.state.get Posm.addr).code.size ≠ 0 →
    pay.Settles →
    (F.start.context.calldata =
        actionsRequest .withoutUnlock (pay.before ++ ⟨0x00, increaseParams t ask⟩ :: pay.after) ∨
      F.start.context.calldata = callbackRequest (pay.before ++ ⟨0x00, increaseParams t ask⟩ :: pay.after)) →
    F.start.context.calldata.length < 2 ^ 32 → Frame.rawFinished F.exit = true →
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      s.child.message.context.calldata = addCalldata (Lp.position (nodeWorldN x) t) ask

/-- **The mint handler's call is the addition call for the position the mint asks for**, numbered
by `nextTokenId` where the frame starts. For a frame of the position manager holding code where it
starts, entered with a mint request's actions
`pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after` (as above), whose payment only
settles, with call data shorter than `2^32` bytes, that finished: every spawn of its spine that
selects `modifyLiquidity` carries exactly `addCalldata ((Addition.mint key lo hi owner).pos W) ask`,
`W` the world the frame starts in (the key and range named, owned by the position manager, salt
`nextPositionNumber W`).

`[antecedent]`: owed by the handler side (WSL): `request_mintCall` (`Proof/LiquidityCallData.lean`)
with `W0 := F.start.state.world`, its salt premise from the mint's read of slot `8` (`MintSlotOf`:
the word `T` read at the mint's first store `y`, with no store on the spine before `y`, is slot `8`
where the frame starts). -/
def MintCallNamed : Prop :=
  ∀ (F : Frame.Run.Node) (pay : Payment) (key : PoolKey) (lo hi : TickIndex) (owner : Address)
    (ask : AddAsk),
    PosmFrame F → FrameSized F → (F.start.state.world.state.get Posm.addr).code.size ≠ 0 →
    pay.Settles →
    (F.start.context.calldata =
        actionsRequest .withoutUnlock (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after) ∨
      F.start.context.calldata =
        callbackRequest (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after)) →
    F.start.context.calldata.length < 2 ^ 32 → Frame.rawFinished F.exit = true →
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      s.child.message.context.calldata =
        addCalldata ((Addition.mint key lo hi owner).pos F.start.state.world) ask

/-- **The mint's stores, where it calls the manager.** For a frame as in `MintCallNamed`, `T` the
next number where it starts, and the key named filed or none filed under its id prefix there
(`KeyFiledAsNamed`): at some node of its spine `T` has no owner (the mint's `ALREADY_MINTED`
check); and at every spawn of its spine that selects `modifyLiquidity`, the record of `T` names the
position asked for (the key and range named, owned by the position manager, salt `T`), and `T`'s
owner is the owner named, read as the position manager reads it (`1`: the lock's holder at that
node; `2`: the position manager; any other: itself).

`[antecedent]`: owed by the handler side (WSL, the mint's value walk, plan GAP 12: the record word
from `decodeKeyS`'s value variant and the range words, the filed words when the tick spacing filed
reads zero, the owner word from `_mint(_mapRecipient(owner), T)`, the holder from `msgSender()`).
`nextTokenId = T + 1` is not needed by the assembly. -/
def MintPostState : Prop :=
  ∀ (F : Frame.Run.Node) (pay : Payment) (key : PoolKey) (lo hi : TickIndex) (owner : Address)
    (ask : AddAsk),
    PosmFrame F → FrameSized F → (F.start.state.world.state.get Posm.addr).code.size ≠ 0 →
    pay.Settles →
    (F.start.context.calldata =
        actionsRequest .withoutUnlock (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after) ∨
      F.start.context.calldata =
        callbackRequest (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after)) →
    F.start.context.calldata.length < 2 ^ 32 → Frame.rawFinished F.exit = true →
    (Addition.mint key lo hi owner).KeyFiledAsNamed F.start.state.world →
    (∃ g ∈ Frame.Run.spine F.run, Lp.owner (nodeWorldN g) (nextPositionNumber F.start.state.world) = 0) ∧
      ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
        calldataSelector s.child.message.context.calldata = selModifyLiquidity →
        Lp.position (nodeWorldN x) (nextPositionNumber F.start.state.world) =
            (Addition.mint key lo hi owner).pos F.start.state.world ∧
          Lp.owner (nodeWorldN x) (nextPositionNumber F.start.state.world) =
            if owner = 1 then locker (nodeWorldN x) else if owner = 2 then Posm.addr else owner

/-- **A mint request is isolated.** For a kept call of a later block that runs the position
manager's code with a mint request `pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ ::
pay.after` (the payment only settling, shorter than `2^32` bytes), sent from a nonzero address,
its action frame `A` and liquidity call `c` as `request_spine` gives them, `T` the next number
where the call starts, under the headline's hash premise for `T` and its key premise:

1. the next number where `A` starts is `T` (nothing mints before the action frame);
2. the key named is filed or none is filed under its id prefix where `A` starts;
3. the record of `T` where `c` reads the pool, and where the call returns, is as where `c` is sent;
4. `T`'s owner where the call returns is as where `c` is sent;
5. the lock's holder where `c` is sent is the request's sender;
6. if `T` had an owner where the call starts, it has one at every node of `A` (no burn runs in
   the request);
7. the position's three manager words where the call returns are as where `A` resumed after `c`.

`[antecedent]`: owed by request isolation (Mac `v4-iso`): 1 is plan GAP 13 (`nextId_at_mint_of`,
`callback_prefix_nextId`, and the `withoutUnlock` twin); 2 the filed words' carry
(`PosmFrameStores.filed`); 3, 4 the record and owner carry from the mint's call (GAP 9, 10b); 5
`request_lockHeld` / `withoutUnlock_lockHeld`; 6 the owner word's carry before the mint; 7
`request_posWords_after` / `withoutUnlock_posWords_after`. -/
def MintRequestIsolated : Prop :=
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
    (Addition.mint key lo hi owner).KeyFiledAsNamed made.start →
    PositionSlotsApart hist after (nextPositionNumber made.start)
      (Lp.owner after (nextPositionNumber made.start)) →
    ∀ (A : Frame.Run.Node) (i : Nat) (c : RanAt A i), ScopeFrame (blockDid blk) A → PosmFrame A →
    Frame.rawFinished A.exit = true →
    c.childNode.start.context.recipient = manager →
    calldataSelector c.made.message.context.calldata = selModifyLiquidity →
    succeeded c.made.result = true →
    liquidityCallsIn (.call made inside after) = [⟨c.made, did c.child, c.state.world⟩] →
    (∀ x ∈ Frame.Run.spine A.run, ∀ sx, nodeSpawn x = some sx →
      calldataSelector sx.child.message.context.calldata = selModifyLiquidity → x = c.node) →
    nextPositionNumber A.start.state.world = nextPositionNumber made.start ∧
      (Addition.mint key lo hi owner).KeyFiledAsNamed A.start.state.world ∧
      Lp.position (readsPoolIn c.made (did c.child)) (nextPositionNumber made.start) =
        Lp.position (nodeWorldN c.node) (nextPositionNumber made.start) ∧
      Lp.position after (nextPositionNumber made.start) =
        Lp.position (nodeWorldN c.node) (nextPositionNumber made.start) ∧
      Lp.owner after (nextPositionNumber made.start) =
        Lp.owner (nodeWorldN c.node) (nextPositionNumber made.start) ∧
      locker (nodeWorldN c.node) = sentBy made ∧
      (Lp.owner made.start (nextPositionNumber made.start) ≠ 0 →
        ∀ g ∈ Frame.Run.spine A.run, Lp.owner (nodeWorldN g) (nextPositionNumber made.start) ≠ 0) ∧
      ∀ j < 3, sload manager after
          (hashSlot (positionPre ((Addition.mint key lo hi owner).pos made.start)) j) =
        sload manager c.state.world
          (hashSlot (positionPre ((Addition.mint key lo hi owner).pos made.start)) j)

/-- **The position a mint asks for is empty where its liquidity call reads the pool** (plan item
(e), consumer form), for a mint request, its action frame and its liquidity call as in
`MintRequestIsolated`.

`[antecedent]`: **pending the user's decision on the mint premise**; the master replaces it by the
form the user picks (a premise at the call's start plus the manager words' carry, or a history
invariant). -/
def UnmintedEmpty : Prop :=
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
    positionLiquidity (readsPoolIn c.made (did c.child)) ((Addition.mint key lo hi owner).pos made.start) = 0

/-! ## 2. Decoding the addition call -/

/-- The addition call, word by word. -/
theorem addCalldata_words (p : Pos) (ask : AddAsk) :
    addCalldata p ask = (wordOf selModifyLiquidity).drop 28 ++
      (p.key.currency0.toU256.toBytes ++ (p.key.currency1.toU256.toBytes ++
      ((Nat.toU256 p.key.fee.val).toBytes ++ ((Nat.toU256 (Blanc.CL.wrapU 256 p.key.tickSpacing.val)).toBytes ++
      (p.key.hooks.toU256.toBytes ++ ((Nat.toU256 (Blanc.CL.wrapU 256 p.lo.val)).toBytes ++
      ((Nat.toU256 (Blanc.CL.wrapU 256 p.hi.val)).toBytes ++
      ((Nat.toU256 ask.liquidity.val).toBytes ++
      ((Nat.toU256 p.salt.toNat).toBytes ++ (wordOf 0x140 ++ Lp.abiBytes ask.hookData)))))))))) := by
  simp only [addCalldata, PoolKey.idPre, addrWord, intWord, wordOf, List.append_assoc]

/-- **The position an addition call names** is the position, its caller its owner. -/
theorem positionNamed_addCalldata {made : Call} {p : Pos} {ask : AddAsk}
    (cd : made.message.context.calldata = addCalldata p ask)
    (caller : made.message.context.caller = p.owner) : positionNamed made = p := by
  have l := U256.length_toBytes
  have hs := sel_drop_length
  unfold positionNamed calldataKey
  simp only [cd, caller, addCalldata_words, calldataWord_succ_of hs (l _), calldataWord_zero_of hs]
  have hfee : p.key.fee.val < 2 ^ 256 := lt_trans p.key.fee.isLt (by norm_num only)
  rcases p with ⟨⟨c0, c1, fee, ts, hk⟩, owner, lo, hi, salt⟩
  simp only [wordAddr_addrWord_toNat, Pos.mk.injEq, PoolKey.mk.injEq, true_and, and_true,
    ofInt_bits_intWord]
  refine ⟨Fin.ext ?_, ?_⟩
  · simp only [U256.toNat_toU256_of_lt hfee, bits, pow_zero, Nat.div_one]
    exact Nat.mod_eq_of_lt fee.isLt
  · rw [U256.toNat_toU256_of_lt salt.toNat_lt]
    exact Jaune.toU256_toNat salt

/-- **The change an addition call asks for** is the figure. -/
theorem liquidityAsked_addCalldata {op : PoolOp} {p : Pos} {ask : AddAsk}
    (cd : op.call.message.context.calldata = addCalldata p ask) :
    op.liquidityAsked = (ask.liquidity.val : Int) := by
  have l := U256.length_toBytes
  have hs := sel_drop_length
  unfold PoolOp.liquidityAsked
  simp only [cd, addCalldata_words, calldataWord_succ_of hs (l _), calldataWord_zero_of hs]
  have lt := ask.liquidity.isLt
  rw [U256.toNat_toU256_of_lt (lt_trans lt (by norm_num only))]
  unfold Blanc.CL.wrapI
  split <;> omega

/-! ## 3. The additions' parameters -/

/-- A word of an action's parameters, read where it lies. -/
theorem action_word_of {code : UInt8} {params pre rest : Bytes} {n k : Nat}
    (h : params = pre ++ (wordOf n ++ rest)) (hl : pre.length = 32 * k) (lt : n < 2 ^ 256) :
    (PosmAction.word ⟨code, params⟩ k).toNat = n := by
  have e : params.drop (32 * k) = wordOf n ++ rest := by rw [h, ← hl, List.drop_left]
  unfold PosmAction.word
  rw [sliceD_of_drop e (by rw [wordOf, U256.length_toBytes]),
    List.take_of_length_le (by rw [wordOf, U256.length_toBytes]), wordOf, U256.toU256_toBytes,
    U256.toNat_toU256_of_lt lt]

theorem increase_max0 (t : U256) (ask : AddAsk) :
    (PosmAction.word ⟨0x00, increaseParams t ask⟩ 2).toNat = ask.max0.val :=
  action_word_of (pre := wordOf t.toNat ++ wordOf ask.liquidity.val)
    (by simp only [increaseParams, List.append_assoc]; rfl)
    (by simp only [List.length_append, wordOf, U256.length_toBytes])
    (lt_trans ask.max0.isLt (by norm_num only))

theorem increase_max1 (t : U256) (ask : AddAsk) :
    (PosmAction.word ⟨0x00, increaseParams t ask⟩ 3).toNat = ask.max1.val :=
  action_word_of (pre := wordOf t.toNat ++ wordOf ask.liquidity.val ++ wordOf ask.max0.val)
    (by simp only [increaseParams, List.append_assoc]; rfl)
    (by simp only [List.length_append, wordOf, U256.length_toBytes])
    (lt_trans ask.max1.isLt (by norm_num only))

theorem mint_max0 (key : PoolKey) (lo hi : TickIndex) (owner : Address) (ask : AddAsk) :
    (PosmAction.word ⟨0x02, mintParams key lo hi owner ask⟩ 8).toNat = ask.max0.val :=
  action_word_of (pre := key.idPre ++ intWord lo ++ intWord hi ++ wordOf ask.liquidity.val)
    (by simp only [mintParams, List.append_assoc]; rfl)
    (by simp only [PoolKey.idPre, addrWord, intWord, List.length_append, wordOf, U256.length_toBytes])
    (lt_trans ask.max0.isLt (by norm_num only))

theorem mint_max1 (key : PoolKey) (lo hi : TickIndex) (owner : Address) (ask : AddAsk) :
    (PosmAction.word ⟨0x02, mintParams key lo hi owner ask⟩ 9).toNat = ask.max1.val :=
  action_word_of
    (pre := key.idPre ++ intWord lo ++ intWord hi ++ wordOf ask.liquidity.val ++ wordOf ask.max0.val)
    (by simp only [mintParams, List.append_assoc]; rfl)
    (by simp only [PoolKey.idPre, addrWord, intWord, List.length_append, wordOf, U256.length_toBytes])
    (lt_trans ask.max1.isLt (by norm_num only))

/-- Every action of an addition request is long enough for the words its handler reads. -/
theorem addition_paramsLong {pay : Payment} (settles : pay.Settles) (move : Addition) (ask : AddAsk) :
    ∀ act ∈ pay.before ++ move.action ask :: pay.after, ParamsLong act := by
  have settled : ∀ act : PosmAction, act.Settles → ParamsLong act := by
    intro act st
    have lo := st.1
    rw [UInt8.le_iff_toNat_le_toNat] at lo
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | h <;> rw [h] at lo <;> exact absurd lo (by decide)
    · rw [h] at lo; exact absurd lo (by decide)
  intro act mem
  rcases List.mem_append.mp mem with m | m
  · exact settled act (settles.1 act m)
  · rcases List.mem_cons.mp m with e | m
    · subst e
      cases move with
      | increase t =>
        refine ⟨fun _ => ?_, fun h => absurd h (show (0x00 : UInt8) ≠ 0x02 by decide)⟩
        simp only [Addition.action, increaseParams, List.length_append, wordOf, U256.length_toBytes]
        omega
      | mint key lo hi owner =>
        refine ⟨fun h => ?_, fun _ => ?_⟩
        · rcases h with h | h
          · exact absurd h (show (0x02 : UInt8) ≠ 0x00 by decide)
          · exact absurd h (show (0x02 : UInt8) ≠ 0x01 by decide)
        · simp only [Addition.action, mintParams, PoolKey.idPre, addrWord, intWord, List.length_append,
            wordOf, U256.length_toBytes]
          omega
    · exact settled act (settles.2 act m)

/-- An `int128` reading of a 128-bit word is zero only for the zero word. -/
theorem wrapI_128_eq_zero {r : Nat} (lt : r < 2 ^ 128) (h : Blanc.CL.wrapI 128 (r : Int) = 0) : r = 0 := by
  unfold Blanc.CL.wrapI at h
  split at h <;> omega

/-- **No fees reported means a zero fees word**: both halves of the reply's second word read as
zero `int128`s, so the word is zero. -/
theorem replyWord_one_of_noFees {out : Bytes} (noFees : ∀ side, feesReported out side = 0) :
    replyWord out 1 = 0 := by
  have lt : replyWord out 1 < 2 ^ 256 := by unfold replyWord; exact U256.toNat_lt _
  have h0 := noFees .token0
  have h1 := noFees .token1
  unfold feesReported balanceDeltaPart at h0 h1
  split at h0
  · split at h1
    · rename_i e; exact absurd e (by decide)
    · generalize replyWord out 1 = x at *
      have z0 := wrapI_128_eq_zero (Nat.mod_lt _ (Nat.two_pow_pos 128)) h0
      have z1 := wrapI_128_eq_zero (Nat.mod_lt _ (Nat.two_pow_pos 128)) h1
      rw [pow_zero, Nat.div_one] at z1
      omega
  · rename_i e; exact absurd e (by decide)

/-- **The mint's bound, with no fees reported** (plan GAP 6), with the reply's first word in
`ModReply`'s form: `principal_bound_mint` with the fees the reply reports zero on each side. -/
theorem principal_bound_mint_noFees_of_take {ask : AddAsk} {out : Bytes} {v2 m0 m1 : U256}
    (checked : MaxIn v2 m0 m1) (len : 64 ≤ out.length) (h2 : v2 = Bytes.toU256 (out.take 32))
    (noFees : ∀ side, feesReported out side = 0)
    (a0 : m0.toNat = ask.max0.val) (a1 : m1.toNat = ask.max1.val) :
    ∀ side, -netOfFees out side ≤ ask.maxOn side :=
  principal_bound_mint checked (replyWords_of_take (v1 := Bytes.toU256 ((out.drop 32).take 32)) len h2 rfl).1
    (replyWord_one_of_noFees noFees) a0 a1

/-- A token whose position is empty is owed no fees. -/
theorem feesOwed_of_empty {w : World} {t : U256} {p : Pos} (record : Lp.position w t = p)
    (empty : positionLiquidity w p = 0) (i : Fin 2) : Lp.feesOwed w t i = 0 := by
  show Blanc.CL.feesOwed _ _ (positionLiquidity w (Lp.position w t)) = 0
  rw [record, empty]
  exact Blanc.CL.feesOwed_zero_liquidity _ _

/-- The action frame's entry, from its call data. -/
theorem actionEntry_of {A : Frame.Run.Node} {acts : List PosmAction}
    (data : A.start.context.calldata = actionsRequest .withoutUnlock acts ∨
      A.start.context.calldata = callbackRequest acts) : ActionEntry A := by
  unfold ActionEntry entrySelector
  rcases data with e | e
  · left
    rw [e, actionsRequest,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  · right
    rw [e, callbackRequest, List.append_assoc,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel

/-! ## 4. The assembly -/

/-- **Uniswap v4: an addition of liquidity does what it asks** (`v4_adds_as_asked_headline`), from
the named antecedents: the liquidity round's walk (`LiquidityRoundCalls`), the two handlers' call
data (`IncreaseCallNamed`, `MintCallNamed`), the owner's carry across an increase request
(`RequestKeepsOwner`), the increased token's existence at its handler's check
(`TokenExistsAtGuard`), the mint's stores (`MintPostState`), a mint request's isolation
(`MintRequestIsolated`) and the minted position's emptiness where its call reads the pool
(`UnmintedEmpty`, pending the user's decision). An increase of figure zero is covered. -/
theorem v4_adds_as_asked_of (rounds : LiquidityRoundCalls) (incNamed : IncreaseCallNamed)
    (mintNamed : MintCallNamed) (owners : RequestKeepsOwner) (guarded : TokenExistsAtGuard)
    (post : MintPostState) (mintIso : MintRequestIsolated) (empty : UnmintedEmpty) :
    v4_adds_as_asked_headline := by
  intro hist freshAt posmFreshAt readAt move ask entry pay forks placed settles short blk member made inside
    after hm carries nonzero filed apart
  obtain ⟨posm, request, kept⟩ := carries
  rw [additionRequest_eq_actionsRequest] at request short
  have low : (move.action ask).code.toNat ≤ 0x02 := by
    cases move with
    | increase => show (0x00 : UInt8).toNat ≤ 0x02; decide
    | mint => show (0x02 : UInt8).toNat ≤ 0x02; decide
  obtain ⟨A, scope, frame, fin, data, shortA, i, c, factsA, itemIn, coded, toManager, sel, keptC,
    ⟨out, reply⟩, -, liqEq, once⟩ :=
    request_spine forks placed rounds settles low entry short member hm posm request kept nonzero
  have sized : FrameSized A := scope.facts.frameSized_core
  have callerC : c.made.message.context.caller = Posm.addr := action_child_caller frame (actionEntry_of data) c
  -- The common tail: from the call's bytes, the record where the pool is read and where the call
  -- returns, and the manager words, everything but the owner and the position's prior state.
  have tail : ∀ (p : Pos) (t : U256), p.owner = Posm.addr →
      c.made.message.context.calldata = addCalldata p ask →
      Lp.position (readsPoolIn c.made (did c.child)) t = p → Lp.position after t = p →
      PositionSlotsApart hist after t (Lp.owner after t) →
      (∀ j < 3, sload manager after (hashSlot (positionPre p) j) =
        sload manager c.state.world (hashSlot (positionPre p) j)) →
      ∀ before : Nat, positionLiquidity (readsPoolIn c.made (did c.child)) p = before →
      AsksOnce p ask (.call made inside after) ⟨c.made, did c.child, c.state.world⟩ out ∧
        (HookTakesNoShare p.key ask.liquidity.val → ∀ side, netOfFees out side =
          -(Blanc.CL.principalUp side.idx ask.liquidity.val p.lo p.hi
            (sqrtPrice (readsPoolIn c.made (did c.child)) p.key)
            (tick (readsPoolIn c.made (did c.child)) p.key) : Int)) ∧
        FeesSettled t p ⟨c.made, did c.child, c.state.world⟩ out after ∧
        Lp.liquidity after t = before + ask.liquidity.val ∧
        (∀ side, feesReported out side = Lp.feesOwed (readsPoolIn c.made (did c.child)) t side.idx) ∧
        64 ≤ out.length := by
    intro p t powner callEq atRead atAfter apartT words before liqBefore
    have namedP : positionNamed c.made = p := positionNamed_addCalldata callEq (callerC.trans powner.symm)
    have named : positionNamed c.made = Lp.position after t := namedP.trans atAfter.symm
    have record : Lp.position (readsPoolIn c.made (did c.child)) t = Lp.position after t :=
      atRead.trans atAfter.symm
    have untouched := request_untouched forks placed member hm posm request kept nonzero c scope toManager sel
      keptC callerC liqEq (positionNamed c.made).key
    have asked := liquidityAsked_addCalldata (op := ⟨c.made, did c.child, c.state.world⟩) callEq
    obtain ⟨exact, fees, afresh⟩ := managerSide_adds forks placed member c factsA itemIn coded toManager
      sel keptC reply apartT named record untouched ask asked
    obtain ⟨-, liqMove, -, long⟩ := managerRemovalMoves hist freshAt posmFreshAt readAt forks placed blk
      member A i c factsA itemIn coded toManager sel keptC after t _ apartT named record untouched
    rw [namedP] at exact afresh liqMove
    rw [asked] at liqMove
    have afterLiq : Lp.liquidity after t = positionLiquidity c.state.world p := by
      unfold Lp.liquidity positionLiquidity
      rw [atAfter, words 0 (by decide)]
    obtain ⟨gl, sg, w', sub, tr, success⟩ := result_of_reply reply
    refine ⟨⟨liqEq, callEq, gl, sg, w', sub, tr, success⟩, exact, ⟨fees, fun side => ?_⟩, ?_, fees,
      long out reply⟩
    · have last : positionLast after p side.idx = positionLast c.state.world p side.idx :=
        words (1 + side.idx.val) (by have := side.idx.isLt; omega)
      rw [last]
      exact afresh side
    · rw [afterLiq]
      omega
  obtain ⟨gl, sg, w', sub, tr, success⟩ := result_of_reply reply
  cases move with
  | increase t =>
    have callEq : c.made.message.context.calldata = addCalldata (Lp.position (nodeWorldN c.node) t) ask :=
      incNamed A pay t ask frame sized scope.posmCodedStart settles data shortA fin c.node c.node_mem _
        c.nodeSpawn sel
    obtain ⟨atC, atRead, atAfter, ownerAfter, liqAtC, words, ownerAll⟩ :=
      request_isolated_keepsOwner rounds owners forks placed entry pay _ settles
        (by show (0x00 : UInt8).toNat ≤ 0x01; decide) short blk member
        made inside after hm posm request kept nonzero A i c scope frame fin toManager sel keptC liqEq t apart
    rw [atC] at callEq
    have liqRead : positionLiquidity (readsPoolIn c.made (did c.child)) (Lp.position made.start t) =
        Lp.liquidity made.start t := by
      have named : positionNamed c.made = Lp.position after t :=
        (positionNamed_addCalldata callEq callerC).trans atAfter.symm
      obtain ⟨r, -⟩ := managerRemovalMoves hist freshAt posmFreshAt readAt forks placed blk
        member A i c factsA itemIn coded toManager sel keptC after t _ apart named
        (atRead.trans atAfter.symm)
        (request_untouched forks placed member hm posm request kept nonzero c scope toManager sel
          keptC callerC liqEq (positionNamed c.made).key)
      rw [positionNamed_addCalldata callEq callerC] at r
      exact r.trans liqAtC
    obtain ⟨asks, exact, settled, moved, -, len⟩ :=
      tail (Lp.position made.start t) t rfl callEq atRead atAfter apart words _ liqRead
    have replyOf : ReplyOf ⟨c.f, c.made.result, false, Frame.settlementCommits c.f c.raw⟩
        (Bytes.toU256 ((out.drop 32).take 32)) (Bytes.toU256 (out.take 32)) :=
      ⟨out, gl, sg, w', sub, tr, success, len, rfl, rfl⟩
    obtain ⟨-, slip, -⟩ := slip_addition settles
      (request_slippage frame sized .withoutUnlock data shortA (addition_paramsLong settles _ ask) fin c.node
        c.node_mem _ c.nodeSpawn sel _ _ replyOf)
    obtain ⟨fits, maxIn⟩ := slip.2.1 rfl
    have maxima := principal_bound_of_take (ask := ask) fits maxIn len rfl rfl (increase_max0 t ask)
      (increase_max1 t ask)
    obtain ⟨g, gIn, gOwned⟩ := guarded A pay t _ (.inl ⟨ask, rfl⟩) frame sized scope.posmCodedStart settles
      data shortA fin
    exact ⟨_, out, asks, ⟨maxima, exact⟩, settled, atAfter, moved, ownerAfter,
      by rwa [ownerAll g gIn] at gOwned⟩
  | mint key lo hi owner =>
    obtain ⟨atFrame, filedA, atRead, atAfter, ownerAfter, held, ownerKept, words⟩ :=
      mintIso hist freshAt posmFreshAt readAt forks placed entry pay key lo hi owner ask settles short blk
        member made inside after hm posm request kept nonzero filed apart A i c scope frame fin toManager sel
        keptC liqEq once
    have callEq := mintNamed A pay key lo hi owner ask frame sized scope.posmCodedStart settles data shortA
      fin c.node c.node_mem _ c.nodeSpawn sel
    obtain ⟨⟨g, gIn, gFree⟩, atSpawn⟩ :=
      post A pay key lo hi owner ask frame sized scope.posmCodedStart settles data shortA fin filedA
    obtain ⟨recC, ownC⟩ := atSpawn c.node c.node_mem _ c.nodeSpawn sel
    have posEq : (Addition.mint key lo hi owner).pos A.start.state.world =
        (Addition.mint key lo hi owner).pos made.start := by
      simp only [Addition.pos, atFrame]
    rw [atFrame] at recC ownC
    rw [posEq] at recC
    rw [posEq] at callEq
    rw [atFrame] at gFree
    have emptyR := empty hist freshAt posmFreshAt readAt forks placed entry pay key lo hi owner ask settles
      short blk member made inside after hm posm request kept nonzero A i c scope frame fin toManager sel
      keptC liqEq
    have readRec := atRead.trans recC
    have afterRec := atAfter.trans recC
    obtain ⟨asks, exact, settled, moved, feesRep, len⟩ :=
      tail _ (nextPositionNumber made.start) rfl callEq readRec afterRec apart words 0 emptyR
    have replyOf : ReplyOf ⟨c.f, c.made.result, false, Frame.settlementCommits c.f c.raw⟩
        (Bytes.toU256 ((out.drop 32).take 32)) (Bytes.toU256 (out.take 32)) :=
      ⟨out, gl, sg, w', sub, tr, success, len, rfl, rfl⟩
    obtain ⟨-, slip, -⟩ := slip_addition settles
      (request_slippage frame sized .withoutUnlock data shortA (addition_paramsLong settles _ ask) fin c.node
        c.node_mem _ c.nodeSpawn sel _ _ replyOf)
    have noFees : ∀ side, feesReported out side = 0 := fun side => by
      rw [feesRep side, feesOwed_of_empty readRec emptyR]; rfl
    have maxima := principal_bound_mint_noFees_of_take (ask := ask) (slip.2.2 rfl) len rfl noFees
      (mint_max0 key lo hi owner ask) (mint_max1 key lo hi owner ask)
    refine ⟨_, out, asks, ⟨maxima, exact⟩, settled, afterRec, moved, ?_, ?_⟩
    · show Lp.owner after (nextPositionNumber made.start) =
        if owner = 1 then sentBy made else if owner = 2 then Posm.addr else owner
      rw [ownerAfter, ownC, held]
    · show Lp.owner made.start (nextPositionNumber made.start) = 0
      by_contra owned
      exact ownerKept owned g gIn gFree

/-- **The removals assembly, closed on the manager side**: `v4_removes_as_asked_of` with the
manager's liquidity accounting proved (`managerRemovalMoves`). -/
theorem v4_removes_as_asked (rounds : LiquidityRoundCalls) (callNamed : DecreaseCallNamed)
    (owners : RequestKeepsOwner) (guarded : TokenExistsAtGuard) : v4_removes_as_asked_headline :=
  v4_removes_as_asked_of rounds callNamed managerRemovalMoves owners guarded

end Blanc.V4.Proof

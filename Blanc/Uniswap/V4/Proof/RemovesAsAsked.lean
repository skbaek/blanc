import Blanc.Uniswap.V4.Headline.IntegrityRemovals
import Blanc.Uniswap.V4.Proof.AsAskedSpine
import Blanc.Uniswap.V4.Proof.AsAskedManagerSideSummary
import Blanc.Uniswap.V4.Proof.SlippageRequest
import Blanc.Uniswap.V4.Proof.AsAskedBounds
import Blanc.Uniswap.V4.Proof.OwedEncoding
import Blanc.Uniswap.V4.Proof.IsolationRequest

/-!
# The removals assembly (WP7): a removal does what it asks, from its pending pieces

Goal `blanc-uniswap-line-v1`, WP7. `v4_removes_as_asked_of` proves the approved statement
`v4_removes_as_asked_headline` (`Headline/IntegrityRemovals.lean`) from five named antecedents, each a
general fact its producer proves once:

* `LiquidityRoundCalls` (`AsAskedSpine`): a finished action frame makes its liquidity call, kept;
  owed by the handler side's walk of the liquidity round.
* `DecreaseCallNamed`: the decrease handler's call to the manager is, byte for byte, the removal
  call for the position its record names where it calls (`removeCalldata`); owed by the handler
  side's calldata theorem (`decreaseWalkP`'s `callBytes`).
* `ManagerRemovalMoves`: the manager's liquidity accounting at the call (the position's liquidity
  is unchanged until the manager reads the pool, then moves by the change asked; a zero change
  needs a nonempty position; the reply is two words); owed by the manager side.
* `RequestKeepsOwnerBefore` and `RequestKeepsOwnerAfter` (`IsolationRequest`): the token's owner at
  every node of the request's own action frame, and where the request returns, is as where it starts;
  owed by request isolation.
  With it, `request_isolated` gives the record, the owner and the manager's words of the position
  (`removalRequestIsolated` repackages it as `RemovalRequestIsolated`).
* `TokenExistsAtGuard`: at some node of the action frame the token has an owner (the handler's
  approval check reverts on a token with none); conjunct 7's source, carried back to where the
  request starts by `request_isolated`'s owner conjunct.

Proved here, not assumed: the spine (`request_spine`), request isolation from the owner's carry (`request_isolated`), `untouched`
(`shell_untouched_liquidityCall`), the manager-side summary (`managerSide_removes`), the minima
(`request_slippage`, `slip_removal`, `principal_bound_min_of_take`), and the decoding of the removal
call (`positionNamed_removeCalldata`, `liquidityAsked_removeCalldata`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline Blanc.Lift
open SlippageRequest (ParamsLong request_slippage slip_removal)
open Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall (ReplyOf)

/-! ## 1. The named antecedents -/

/-- **The decrease handler's call is the removal call for the position its record names.** For a
frame of the position manager entered with a removal request's actions
`pay.before ++ ⟨0x01, decreaseParamsFor t ask⟩ :: pay.after` (as `modifyLiquiditiesWithoutUnlock`,
or as `unlockCallback` called back with them), whose payment only settles, with call data shorter
than `2^32` bytes, that finished: every spawn of its spine that selects the manager's
`modifyLiquidity` carries exactly `removeCalldata (Lp.position w t) ask`, `w` the world at the
spawning node.

`[antecedent]`: owed by the handler side (WSL), the calldata theorem of the decrease
(`HandlerSlippageWalks.decreaseWalkP`'s `callBytes`, with the key words read from the record). -/
def DecreaseCallNamed : Prop :=
  ∀ (F : Frame.Run.Node) (pay : Payment) (t : U256) (ask : RemoveAsk),
    PosmFrame F → FrameSized F → (F.start.state.world.state.get Posm.addr).code.size ≠ 0 →
    pay.Settles →
    (F.start.context.calldata =
        actionsRequest .withoutUnlock (pay.before ++ ⟨0x01, decreaseParamsFor t ask⟩ :: pay.after) ∨
      F.start.context.calldata = callbackRequest (pay.before ++ ⟨0x01, decreaseParamsFor t ask⟩ :: pay.after)) →
    F.start.context.calldata.length < 2 ^ 32 → Frame.rawFinished F.exit = true →
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      s.child.message.context.calldata = removeCalldata (Lp.position (nodeWorldN x) t) ask

/-- **The manager's liquidity accounting at a liquidity call**, under `managerSide_removes`'s
premises for the call `c` (`p` the position it names, `R` where it reads the pool): the position's
liquidity at `R` is as where `c` was sent; where the caller resumes it is that plus the change
asked; a change of zero was asked of a nonempty position (`CannotUpdateEmptyPosition`); and a reply
is at least two words.

`[antecedent]`: owed by the manager side (WSL, `AsAskedManagerSide*`: `liquidity_updated_frame` with
`untouched` across the hooks, `ModifyLiquidityZeroNonempty`, the reply's `abi.encode`). -/
def ManagerRemovalMoves : Prop :=
  ∀ (hist : History) (freshAt posmFreshAt readAt : Nat), UnderManagerForks hist →
    ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    ∀ blk ∈ hist.runs.drop (readAt + 1), ∀ (P : Frame.Run.Node) (i : Nat) (c : RanAt P i),
    FrameEntryFacts P → c.item ∈ everywhere (blockDid blk) →
    ((nodeWorldN c.node).state.get manager).code.size ≠ 0 →
    c.childNode.start.context.recipient = manager →
    calldataSelector c.made.message.context.calldata = selModifyLiquidity →
    succeeded c.made.result = true →
    ∀ (after : World) (t : U256) (a : Address), PositionSlotsApart hist after t a →
    positionNamed c.made = Lp.position after t →
    Lp.position (readsPoolIn c.made (did c.child)) t = Lp.position after t →
    (∀ m ∈ Frame.Run.spine c.childNode.run, ∀ op ∈ opsOf (positionNamed c.made).key (nodeRawItems m),
      ¬ op.IsLiquidityCallOn (positionNamed c.made)) →
    positionLiquidity (readsPoolIn c.made (did c.child)) (positionNamed c.made) =
        positionLiquidity (nodeWorldN c.node) (positionNamed c.made) ∧
      (positionLiquidity c.state.world (positionNamed c.made) : Int) =
        positionLiquidity (readsPoolIn c.made (did c.child)) (positionNamed c.made) +
          (⟨c.made, did c.child, c.state.world⟩ : PoolOp).liquidityAsked ∧
      ((⟨c.made, did c.child, c.state.world⟩ : PoolOp).liquidityAsked = 0 →
        0 < positionLiquidity (readsPoolIn c.made (did c.child)) (positionNamed c.made)) ∧
      ∀ out, replyBytes? c.made.result = some out → 64 ≤ out.length

/-- **A request with one increase or decrease is isolated.** For a kept call of a later block that
runs the position manager's code with a request `pay.before ++ a :: pay.after` (`a` an increase or
a decrease, the payment only settling, shorter than `2^32` bytes), sent from a nonzero address, its
action frame `A` and liquidity call `c` as `request_spine` gives them, and a token `t` under the
headline's hash premise whose record names, where `c` is sent, the position `c` names: the record
of `t` names one position where `c` is sent, where `c` reads the pool, where the call returns and
where it starts; `t`'s owner is the same where it returns as where it starts; the position's
liquidity where `c` is sent is as where the call starts; and the position's three manager words
(liquidity and the two fee snapshots) where the call returns are as where `A` resumed after `c`.

`[antecedent]`: owed by request isolation (Mac `v4-iso`: `request_isolated`; the words' carry is
`request_posWords_after` / `withoutUnlock_posWords_after` plus `ReachedFrame.returns`). -/
def RemovalRequestIsolated : Prop :=
  ∀ (hist : History) (freshAt posmFreshAt readAt : Nat), UnderManagerForks hist →
    ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    ∀ (entry : Headline.Entry) (pay : Payment) (a : PosmAction), pay.Settles → a.code.toNat ≤ 0x01 →
    (actionsRequest entry (pay.before ++ a :: pay.after)).length < 2 ^ 32 →
    ∀ blk ∈ hist.runs.drop (readAt + 1), ∀ (made : Call) (inside : List Item) (after : World),
    Item.call made inside after ∈ everywhere (blockDid blk) → Lp.RunsPosm made.message.context →
    made.message.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after) →
    succeeded made.result = true → sentBy made ≠ 0 →
    ∀ (A : Frame.Run.Node) (i : Nat) (c : RanAt A i), ScopeFrame (blockDid blk) A → PosmFrame A →
    Frame.rawFinished A.exit = true →
    c.childNode.start.context.recipient = manager →
    calldataSelector c.made.message.context.calldata = selModifyLiquidity →
    succeeded c.made.result = true →
    liquidityCallsIn (.call made inside after) = [⟨c.made, did c.child, c.state.world⟩] →
    (∀ x ∈ Frame.Run.spine A.run, ∀ sx, nodeSpawn x = some sx →
      calldataSelector sx.child.message.context.calldata = selModifyLiquidity → x = c.node) →
    ∀ t : U256, PositionSlotsApart hist after t (Lp.owner after t) →
    positionNamed c.made = Lp.position (nodeWorldN c.node) t →
    Lp.position (nodeWorldN c.node) t = Lp.position made.start t ∧
      Lp.position (readsPoolIn c.made (did c.child)) t = Lp.position made.start t ∧
      Lp.position after t = Lp.position made.start t ∧
      Lp.owner after t = Lp.owner made.start t ∧
      positionLiquidity (nodeWorldN c.node) (Lp.position made.start t) =
        positionLiquidity made.start (Lp.position made.start t) ∧
      ∀ j < 3, sload manager after (hashSlot (positionPre (Lp.position made.start t)) j) =
        sload manager c.state.world (hashSlot (positionPre (Lp.position made.start t)) j)

/-- **The token an increase or a decrease acts on exists where its handler checks it.** For a
frame of the position manager holding code where it starts, entered with a request whose one
non-settling action is an increase or a decrease of token `t` (as `modifyLiquiditiesWithoutUnlock`,
or as `unlockCallback` called back with it), whose payment only settles, with call data shorter
than `2^32` bytes, that finished: at some node of its spine the token has an owner.

`[antecedent]`: owed by the handler side (WSL): the handlers' approval check
(`_isApprovedOrOwner`, solmate's `ownerOf`, which reverts `NOT_MINTED` on owner zero) at its node of
the spine (the guard walk, `guardWalk`'s owner read). Conjunct 7 of both assemblies: request
isolation carries the owner from every node of the action frame back to where the request starts
(`request_isolated`'s last conjunct, from `RequestKeepsOwnerBefore`). -/
def TokenExistsAtGuard : Prop :=
  ∀ (F : Frame.Run.Node) (pay : Payment) (t : U256) (a : PosmAction),
    ((∃ ask : AddAsk, a = ⟨0x00, increaseParams t ask⟩) ∨
      ∃ ask : RemoveAsk, a = ⟨0x01, decreaseParamsFor t ask⟩) →
    PosmFrame F → FrameSized F → (F.start.state.world.state.get Posm.addr).code.size ≠ 0 →
    pay.Settles →
    (F.start.context.calldata = actionsRequest .withoutUnlock (pay.before ++ a :: pay.after) ∨
      F.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after)) →
    F.start.context.calldata.length < 2 ^ 32 → Frame.rawFinished F.exit = true →
    ∃ g ∈ Frame.Run.spine F.run, Lp.owner (nodeWorldN g) t ≠ 0

/-- **`RemovalRequestIsolated`, from request isolation** (`request_isolated`, Mac `v4-iso`), under
the liquidity round's walk and the owner's carry `RequestKeepsOwnerBefore`/`RequestKeepsOwnerAfter`. -/
theorem removalRequestIsolated (rounds : LiquidityRoundCalls) (ownersBefore : RequestKeepsOwnerBefore)
    (ownersAfter : RequestKeepsOwnerAfter) :
    RemovalRequestIsolated := by
  intro hist freshAt posmFreshAt readAt forks placed entry pay a settles low short blk member made inside
    after hm posm request kept nonzero A i c scopeA frameA finA toManager selC keptC liq _ t apart _
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := request_isolated rounds ownersBefore ownersAfter forks placed entry pay a settles low
    short blk member made inside after hm posm request kept nonzero A i c scopeA frameA finA toManager selC
    keptC liq t apart
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## 2. Decoding the removal call -/

theorem calldataWord_succ_of {s z rest : Bytes} (hs : s.length = 4) (hz : z.length = 32) (k : Nat) :
    calldataWord (s ++ (z ++ rest)) (k + 1) = calldataWord (s ++ rest) k := by
  have e : (s ++ (z ++ rest)).drop (4 + 32 * (k + 1)) = (s ++ rest).drop (4 + 32 * k) := by
    rw [show 4 + 32 * (k + 1) = s.length + (z.length + 32 * k) by omega,
      show 4 + 32 * k = s.length + 32 * k by omega]
    simp only [List.drop_append, Nat.add_sub_cancel_left, List.drop_eq_nil_of_le, Nat.le_add_right,
      List.nil_append]
  unfold calldataWord
  rw [e]

theorem calldataWord_zero_of {s rest : Bytes} (hs : s.length = 4) (y : U256) :
    calldataWord (s ++ (y.toBytes ++ rest)) 0 = y.toNat := by
  unfold calldataWord
  rw [Nat.mul_zero, Nat.add_zero, List.drop_left' hs, List.append_assoc,
    List.take_left' (U256.length_toBytes y), U256.toU256_toBytes]

/-- An `int24` written as a two's-complement word reads back through its low 24 bits. -/
theorem ofInt_bits_intWord (x : TickIndex) :
    TickIndex.ofInt ((bits (Nat.toU256 (Blanc.CL.wrapU 256 x.val)).toNat 0 24 : Nat) : Int) = x := by
  apply Subtype.ext
  rw [U256.toNat_toU256_of_lt (Blanc.CL.wrapU_lt 256 _)]
  unfold TickIndex.ofInt bits
  simp only [pow_zero, Nat.div_one]
  have hm : ((Blanc.CL.wrapU 256 x.val % 2 ^ 24 : Nat) : Int) = x.val % (2 ^ 24 : Int) := by
    rw [Int.natCast_emod, Blanc.CL.wrapU_emod]
    exact Int.emod_emod_of_dvd _ ⟨2 ^ 232, by norm_num only⟩
  show Blanc.CL.wrapI 24 _ = x.val
  rw [hm]
  calc Blanc.CL.wrapI 24 (x.val % (2 ^ 24 : Int)) = Blanc.CL.wrapI 24 x.val := by
        unfold Blanc.CL.wrapI; rw [Int.emod_emod_of_dvd _ (dvd_refl _)]
    _ = x.val := Blanc.CL.wrapI_of_inI (by norm_num only) x.property

/-- The removal call, word by word. -/
theorem removeCalldata_words (p : Pos) (ask : RemoveAsk) :
    removeCalldata p ask = (wordOf selModifyLiquidity).drop 28 ++
      (p.key.currency0.toU256.toBytes ++ (p.key.currency1.toU256.toBytes ++
      ((Nat.toU256 p.key.fee.val).toBytes ++ ((Nat.toU256 (Blanc.CL.wrapU 256 p.key.tickSpacing.val)).toBytes ++
      (p.key.hooks.toU256.toBytes ++ ((Nat.toU256 (Blanc.CL.wrapU 256 p.lo.val)).toBytes ++
      ((Nat.toU256 (Blanc.CL.wrapU 256 p.hi.val)).toBytes ++
      ((Nat.toU256 (Blanc.CL.wrapU 256 (-(ask.liquidity.val : Int)))).toBytes ++
      ((Nat.toU256 p.salt.toNat).toBytes ++ (wordOf 0x140 ++ Lp.abiBytes ask.hookData)))))))))) := by
  simp only [removeCalldata, PoolKey.idPre, addrWord, intWord, wordOf, List.append_assoc]

theorem sel_drop_length : ((wordOf selModifyLiquidity).drop 28).length = 4 := by
  simp only [List.length_drop, wordOf, U256.length_toBytes]

/-- **The position a removal call names** is the position, its caller its owner. -/
theorem positionNamed_removeCalldata {made : Call} {p : Pos} {ask : RemoveAsk}
    (cd : made.message.context.calldata = removeCalldata p ask)
    (caller : made.message.context.caller = p.owner) : positionNamed made = p := by
  have l := U256.length_toBytes
  have hs := sel_drop_length
  unfold positionNamed calldataKey
  simp only [cd, caller, removeCalldata_words, calldataWord_succ_of hs (l _), calldataWord_zero_of hs]
  have hfee : p.key.fee.val < 2 ^ 256 := lt_trans p.key.fee.isLt (by norm_num only)
  rcases p with ⟨⟨c0, c1, fee, ts, hk⟩, owner, lo, hi, salt⟩
  simp only [wordAddr_addrWord_toNat, Pos.mk.injEq, PoolKey.mk.injEq, true_and, and_true,
    ofInt_bits_intWord]
  refine ⟨Fin.ext ?_, ?_⟩
  · simp only [U256.toNat_toU256_of_lt hfee, bits, pow_zero, Nat.div_one]
    exact Nat.mod_eq_of_lt fee.isLt
  · rw [U256.toNat_toU256_of_lt salt.toNat_lt]
    exact Jaune.toU256_toNat salt

/-- **The change a removal call asks for** is the amount, negated. -/
theorem liquidityAsked_removeCalldata {op : PoolOp} {p : Pos} {ask : RemoveAsk}
    (cd : op.call.message.context.calldata = removeCalldata p ask) :
    op.liquidityAsked = -(ask.liquidity.val : Int) := by
  have l := U256.length_toBytes
  have hs := sel_drop_length
  unfold PoolOp.liquidityAsked
  simp only [cd, removeCalldata_words, calldataWord_succ_of hs (l _), calldataWord_zero_of hs]
  rw [U256.toNat_toU256_of_lt (Blanc.CL.wrapU_lt 256 _), Blanc.CL.wrapU_emod]
  have lt := ask.liquidity.isLt
  unfold Blanc.CL.wrapI
  rw [Int.emod_emod_of_dvd _ (dvd_refl _)]
  split <;> omega

/-! ## 3. The decrease's parameters -/

theorem decreaseParams_drop (t : U256) (ask : RemoveAsk) (k : Nat) (hk : k < 4) :
    (decreaseParamsFor t ask).drop (32 * k) =
      ([wordOf t.toNat, wordOf ask.liquidity.val, wordOf ask.min0.val, wordOf ask.min1.val].drop k).flatten ++
        (wordOf 160 ++ Lp.abiBytes ask.hookData) := by
  have l : ∀ n : Nat, (wordOf n).length = 32 := fun n => U256.length_toBytes _
  unfold decreaseParamsFor
  simp only [List.append_assoc]
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rw [show 32 * 1 = 32 from rfl, List.drop_left' (l _)]; rfl
  | 2, _ => rw [show 32 * 2 = 32 + 32 from rfl, ← List.drop_drop, List.drop_left' (l _), List.drop_left' (l _)]; rfl
  | 3, _ =>
    rw [show 32 * 3 = 32 + (32 + 32) from rfl, ← List.drop_drop, ← List.drop_drop, List.drop_left' (l _),
      List.drop_left' (l _), List.drop_left' (l _)]; rfl

theorem decrease_word {t : U256} {ask : RemoveAsk} {k n : Nat} (hk : k < 4)
    (hn : [wordOf t.toNat, wordOf ask.liquidity.val, wordOf ask.min0.val, wordOf ask.min1.val].drop k =
      wordOf n :: ([wordOf t.toNat, wordOf ask.liquidity.val, wordOf ask.min0.val, wordOf ask.min1.val].drop (k + 1)))
    (lt : n < 2 ^ 256) :
    (PosmAction.word ⟨0x01, decreaseParamsFor t ask⟩ k).toNat = n := by
  have e := decreaseParams_drop t ask k hk
  rw [hn, List.flatten_cons, List.append_assoc] at e
  unfold PosmAction.word
  rw [sliceD_of_drop e (by rw [wordOf, U256.length_toBytes]),
    List.take_of_length_le (by rw [wordOf, U256.length_toBytes]), wordOf, U256.toU256_toBytes,
    U256.toNat_toU256_of_lt lt]

theorem decrease_min0 (t : U256) (ask : RemoveAsk) :
    (PosmAction.word ⟨0x01, decreaseParamsFor t ask⟩ 2).toNat = ask.min0.val :=
  decrease_word (by decide) rfl (lt_trans ask.min0.isLt (by norm_num only))

theorem decrease_min1 (t : U256) (ask : RemoveAsk) :
    (PosmAction.word ⟨0x01, decreaseParamsFor t ask⟩ 3).toNat = ask.min1.val :=
  decrease_word (by decide) rfl (lt_trans ask.min1.isLt (by norm_num only))

/-- Every action of a removal request is long enough for the words its handler reads. -/
theorem removal_paramsLong {pay : Payment} (settles : pay.Settles) (t : U256) (ask : RemoveAsk) :
    ∀ act ∈ pay.before ++ ⟨0x01, decreaseParamsFor t ask⟩ :: pay.after, ParamsLong act := by
  have settled : ∀ act : PosmAction, act.Settles → ParamsLong act := by
    intro act st
    have lo := st.1
    rw [UInt8.le_iff_toNat_le_toNat] at lo
    have e : (0x0b : UInt8).toNat = 11 := rfl
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | h <;> rw [h] at lo <;> exact absurd lo (by decide)
    · rw [h] at lo; exact absurd lo (by decide)
  intro act mem
  rcases List.mem_append.mp mem with m | m
  · exact settled act (settles.1 act m)
  · rcases List.mem_cons.mp m with e | m
    · subst e
      refine ⟨fun _ => ?_, fun h => absurd h (show (0x01 : UInt8) ≠ 0x02 by decide)⟩
      simp only [decreaseParamsFor, List.length_append, wordOf, U256.length_toBytes]
      omega
    · exact settled act (settles.2 act m)

/-- A reply read off a successful result. -/
theorem result_of_reply {r : Except Fault Frame.Result} {out : Bytes} (h : replyBytes? r = some out) :
    ∃ gl sg w' sub tr, r = .ok (.success out gl sg w' sub tr) := by
  rcases r with _ | ⟨_ | _⟩ <;> simp only [replyBytes?, reduceCtorEq] at h
  · cases Option.some.inj h
    exact ⟨_, _, _, _, _, rfl⟩

/-! ## 4. `untouched`, from the request's frame -/

/-- **The request's liquidity call runs inside the request's own frame**: its item is among what the
request's code did. -/
theorem liq_listed {made : Call} {inside : List Item} {after : World} {liq : CallMade}
    (posm : Lp.RunsPosm made.message.context) (mem : liq ∈ liquidityCallsIn (.call made inside after))
    (toManager : liq.call.message.context.recipient = manager) :
    Item.call liq.call liq.inside liq.after ∈ everywhere inside := by
  unfold liquidityCallsIn at mem
  obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.mp (List.mem_filter.mp mem).1
  cases x with
  | step _ => cases hxe
  | call m i a =>
    cases hxe
    have h := mem_everywhere_of_ownCalls _ hx
    simp only [everywhere, List.append_nil, List.mem_cons] at h
    rcases h with same | inner
    · cases same
      exact absurd (toManager.symm.trans posm.1) CarryFrm.manager_ne_posm
    · exact inner

/-- **`untouched` for a request's liquidity call**: below the call `c` the request's liquidity
calls are, the position manager sends no liquidity call (`shell_untouched_liquidityCall`, the
request's own frame from the reach). -/
theorem request_untouched {hist : History} {freshAt posmFreshAt readAt : Nat}
    (forks : UnderManagerForks hist) (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    {blk : Block.Run hist.cfg} (member : blk ∈ hist.runs.drop (readAt + 1))
    {made : Call} {inside : List Item} {after : World}
    (hm : Item.call made inside after ∈ everywhere (blockDid blk)) (posm : Lp.RunsPosm made.message.context)
    {entry : Headline.Entry} {acts : List PosmAction}
    (request : made.message.context.calldata = actionsRequest entry acts)
    (kept : succeeded made.result = true) (nonzero : sentBy made ≠ 0)
    {A : Frame.Run.Node} {i : Nat} (c : RanAt A i) (scope : ScopeFrame (blockDid blk) A)
    (toManager : c.childNode.start.context.recipient = manager)
    (sel : calldataSelector c.made.message.context.calldata = selModifyLiquidity)
    (keptC : succeeded c.made.result = true)
    (caller : c.made.message.context.caller = Posm.addr)
    (liqEq : liquidityCallsIn (.call made inside after) = [⟨c.made, did c.child, c.state.world⟩])
    (key : PoolKey) :
    ∀ m ∈ Frame.Run.spine c.childNode.run, ∀ op ∈ opsOf key (nodeRawItems m),
      ¬ op.IsLiquidityCallOn (positionNamed c.made) := by
  obtain ⟨runs, -, reach⟩ := call_reached forks placed member
  have callsBack : ManagerCallsBackToUnlocker (blockDid blk) := by
    refine managerCallbackStatement hist freshAt posmFreshAt readAt forks placed blk ?_
    have split : hist.runs.drop (readAt + 1) = (hist.runs.drop (freshAt + 1)).drop (readAt - freshAt) := by
      rw [List.drop_drop]
      congr 1
      have := placed.2.1
      omega
    rw [split] at member
    exact List.mem_of_mem_drop member
  obtain ⟨G, reached⟩ := reach made inside after hm (.inr posm.1) kept
  have ctxC : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
  have toManagerF : c.f.message.context.recipient = manager := by rw [← ctxC]; exact toManager
  have recipientG : G.start.context.recipient = Posm.addr := by rw [← reached.context]; exact posm.1
  have nonzeroG : senderOf G ≠ 0 := by unfold senderOf; rw [← reached.context]; exact nonzero
  have entryG : entrySelector G ∈ shellSelectors := by
    unfold entrySelector
    rw [← reached.context, request]
    cases entry with
    | unlocking deadline =>
      rw [actionsRequest, List.append_assoc, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes]),
        show (Bytes.toU256 (List.drop 28 (wordOf selModifyLiquidities))).toNat = selModifyLiquidities by
          decide +kernel]
      exact List.mem_cons_self
    | withoutUnlock =>
      rw [actionsRequest,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes]),
        show (Bytes.toU256 (List.drop 28 (wordOf selModifyLiquiditiesWithoutUnlock))).toNat =
          selModifyLiquiditiesWithoutUnlock by decide +kernel]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  have listed : c.item ∈ everywhere (did G.run) := by
    have h := liq_listed posm (liq := ⟨c.made, did c.child, c.state.world⟩)
      (by rw [liqEq]; exact List.mem_singleton_self _) toManagerF
    rw [reached.insideEq] at h
    unfold RanAt.item
    rwa [ite_eq_left keptC]
  exact shell_untouched_liquidityCall runs callsBack reached.scope recipientG entryG nonzeroG c scope keptC
    listed toManagerF sel caller key

/-! ## 5. The assembly -/

/-- **Uniswap v4: a removal of liquidity does what it asks** (`v4_removes_as_asked_headline`), from
the five named antecedents: the liquidity round's walk (`LiquidityRoundCalls`), the decrease's call
data (`DecreaseCallNamed`), the manager's liquidity accounting (`ManagerRemovalMoves`, proved as
`managerRemovalMoves`), the owner's carry across the request (`RequestKeepsOwnerBefore`,
`RequestKeepsOwnerAfter`) and the token's
existence at the handler's check (`TokenExistsAtGuard`). A decrease of
zero (fee collection) is covered: its liquidity is unchanged, and its position is nonempty. -/
theorem v4_removes_as_asked_of (rounds : LiquidityRoundCalls) (callNamed : DecreaseCallNamed)
    (moves : ManagerRemovalMoves) (ownersBefore : RequestKeepsOwnerBefore)
    (ownersAfter : RequestKeepsOwnerAfter) (guarded : TokenExistsAtGuard) :
    v4_removes_as_asked_headline := by
  intro hist freshAt posmFreshAt readAt t ask entry pay forks placed settles short blk member made inside
    after hm carries nonzero apart
  obtain ⟨posm, request, kept⟩ := carries
  have low : (⟨0x01, decreaseParamsFor t ask⟩ : PosmAction).code.toNat ≤ 0x02 := by
    show (0x01 : UInt8).toNat ≤ 0x02; decide
  obtain ⟨A, scope, frame, fin, data, shortA, i, c, factsA, itemIn, coded, toManager, sel, keptC,
    ⟨out, reply⟩, -, liqEq, -⟩ :=
    request_spine forks placed rounds settles low entry short member hm posm request kept nonzero
  have sized : FrameSized A := scope.facts.frameSized_core
  have callEq : c.made.message.context.calldata = removeCalldata (Lp.position (nodeWorldN c.node) t) ask :=
    callNamed A pay t ask frame sized scope.posmCodedStart settles data shortA fin c.node c.node_mem _
      c.nodeSpawn sel
  have entryA : ActionEntry A := by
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
  have callerC : c.made.message.context.caller = Posm.addr := action_child_caller frame entryA c
  have namedC : positionNamed c.made = Lp.position (nodeWorldN c.node) t :=
    positionNamed_removeCalldata callEq callerC
  obtain ⟨atC, atRead, atAfter, ownerAfter, liqAtC, words, A', scope', frame', fin', data', short', -, -, -,
    -, -, -, -, ownerAll⟩ :=
    request_isolated rounds ownersBefore ownersAfter forks placed entry pay _ settles
      (by show (0x01 : UInt8).toNat ≤ 0x01; decide) short blk member
      made inside after hm posm request kept nonzero A i c scope frame fin toManager sel keptC liqEq t apart
  have namedP : positionNamed c.made = Lp.position made.start t := namedC.trans atC
  have named : positionNamed c.made = Lp.position after t := namedP.trans atAfter.symm
  have record : Lp.position (readsPoolIn c.made (did c.child)) t = Lp.position after t :=
    atRead.trans atAfter.symm
  have untouched := request_untouched forks placed member hm posm request kept nonzero c scope toManager sel
    keptC callerC liqEq (positionNamed c.made).key
  have asked := liquidityAsked_removeCalldata (op := ⟨c.made, did c.child, c.state.world⟩) callEq
  obtain ⟨exact, fees, afresh⟩ := managerSide_removes forks placed member c factsA itemIn coded toManager
    sel keptC reply apart named record untouched ask asked
  obtain ⟨liqRead, liqMove, -, long⟩ := moves hist freshAt posmFreshAt readAt forks placed blk
    member A i c factsA itemIn coded toManager sel keptC after t _ apart named record untouched
  rw [namedP] at exact afresh liqRead liqMove
  rw [asked] at liqMove
  -- The liquidity, where the call starts and where it returns.
  have startLiq : Lp.liquidity made.start t =
      positionLiquidity (readsPoolIn c.made (did c.child)) (Lp.position made.start t) :=
    (liqRead.trans liqAtC).symm
  have afterLiq : Lp.liquidity after t = positionLiquidity c.state.world (Lp.position made.start t) := by
    unfold Lp.liquidity positionLiquidity
    rw [atAfter, words 0 (by decide)]
  have moved : Lp.liquidity made.start t = Lp.liquidity after t + ask.liquidity.val := by
    rw [startLiq, afterLiq]
    omega
  -- The minima, from the decrease's slippage check.
  obtain ⟨gl, sg, w', sub, tr, success⟩ := result_of_reply reply
  have len := long out reply
  have replyOf : ReplyOf ⟨c.f, c.made.result, false, Frame.settlementCommits c.f c.raw⟩
      (Bytes.toU256 ((out.drop 32).take 32)) (Bytes.toU256 (out.take 32)) :=
    ⟨out, gl, sg, w', sub, tr, success, len, rfl, rfl⟩
  obtain ⟨-, -, -, fits, minOut⟩ := slip_removal settles
    (request_slippage frame sized .withoutUnlock data shortA (removal_paramsLong settles t ask) fin c.node
      c.node_mem _ c.nodeSpawn sel _ _ replyOf)
  have minima := principal_bound_min_of_take (ask := ask) fits minOut len rfl rfl (decrease_min0 t ask)
    (decrease_min1 t ask)
  refine ⟨⟨c.made, did c.child, c.state.world⟩, out,
    ⟨liqEq, by rw [callEq, atC], gl, sg, w', sub, tr, success⟩, ⟨minima, exact⟩,
    ⟨fees, fun guard side => ?_⟩, atAfter, moved, ownerAfter, ?_⟩
  · have last : positionLast after (Lp.position made.start t) side.idx =
        positionLast c.state.world (Lp.position made.start t) side.idx :=
      words (1 + side.idx.val) (by have := side.idx.isLt; omega)
    rw [last]
    exact afresh (by rw [← startLiq]; exact_mod_cast guard) side
  · obtain ⟨g, gIn, gOwned⟩ := guarded A' pay t _ (.inr ⟨ask, rfl⟩) frame' scope'.facts.frameSized_core
      scope'.posmCodedStart settles data' short' fin'
    rwa [ownerAll g gIn] at gOwned

end Blanc.V4.Proof

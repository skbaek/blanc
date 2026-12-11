import Blanc.Uniswap.V4.Proof.MintWindowInv
import Blanc.Uniswap.V4.Proof.IsolationRequest
import Blanc.Uniswap.V4.Proof.RoundCallWalk

/-!
# The mint base carry: from the single-token invariant at a request's start to `UnmintedEmptyFrom`

Goal `blanc-uniswap-line-v1`, brief `v4-mac-mintcarry-20261212`. The mint's base case
(`UnmintedEmptyFrom`, `Proof/MintBase.lean`) on the wrap-free route, with the **single-token**
invariant: for the watched token `T` and a position `P = ⟨key, Posm.addr, lo, hi, T⟩` of the position
manager at salt `T`, if the manager records liquidity for `P` then `T` has an owner and its record
names `P` (`MintInv`).

The reduction from that invariant, read where a kept request of the position manager starts
(`MintInvCarried`), to `UnmintedEmptyFrom` was proved here for the invariant before route (B); it is
being restated for route (B) (master decision 2026-12-12), where it also needs the request that
mints `T` to keep a key filed for good under `P`'s id prefix. Its plan:

* at the mint request's start `T` has no owner (the request's owner facts, `mintRequest_frame_owner`,
  against the mint's `ALREADY_MINTED` check, `MintAtCallRequest.mintAtCallBase`), so the invariant
  makes `P`'s liquidity zero there;
* `P`'s manager words are kept from the request's start to its liquidity call
  (`request_posWords_before`, the words half of `request_isolated_own` for any action up to a mint);
* the manager's before-hook leaves `P`'s liquidity where the call reads the pool
  (`managerRemovalMoves`, first conjunct).

`MintInvCarried` itself is the history carry of `MintInv` from the end of block `posmFreshAt`
(`ManagerEmptyForPosmAt`) over every block and kept call, jumping the burn's manager call. It is not
proved here; see the worker report of 2026-12-12 (`v4-mac-mintcarry`) for its plan and cost.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## 1. The single-token invariant -/

/-- **Another key is filed for good under the prefix of `p`'s pool id**, in world `w`: the key
the position manager has filed under the top 200 bits of `p`'s pool id has a nonzero tick spacing,
so the position manager never rewrites it (it files a key only where the filed tick spacing reads
zero), and it is not `p`'s key. A mint of `p`'s key then records that other key. -/
def FiledOther (p : Pos) (w : World) : Prop :=
  (filedUnder w (bits p.key.id 56 200)).tickSpacing.val ≠ 0 ∧ filedUnder w (bits p.key.id 56 200) ≠ p.key

/-- **What the position manager hashed in the history**: the input of every `KECCAK256` its code
executed in the history's blocks. The hash premise (`PositionSlotsApart`, through
`AccountSlotsApart`) keeps every one of these preimages' slots apart. -/
def posmHashed (hist : History) : List Bytes :=
  hist.runs.flatMap fun r => hashedBy Posm.addr (blockDid r)

/-- **The single-token invariant** (route (ii), master decision 2026-12-12): in world `w`, if the
manager records liquidity for position `p`, then token `t` has an owner, its record names `p`, and
the preimage of the pool-key slot its record files (`Posm.poolKeyPre w t`) is among what the position
manager hashed in the history (`posmHashed`), so the hash premise keeps that filed key's words apart,
and `p`'s key has a nonzero tick spacing (the manager holds no liquidity under a key of spacing zero,
`NestedZeroSpacing`; the in-request carry uses it to refute a filing over the record's filed key);
or another key is filed for good under `p`'s id prefix (`FiledOther`). Used with `p` a position of
the position manager at salt `t`. The second case is refuted where it is used: the request that
mints `t` records `p`, with `p`'s id bits, by its return, which a key filed for good under them
forbids. -/
def MintInv (hist : History) (t : U256) (p : Pos) (w : World) : Prop :=
  positionLiquidity w p ≠ 0 →
    (Lp.owner w t ≠ 0 ∧ Lp.position w t = p ∧ Posm.poolKeyPre w t ∈ posmHashed hist ∧
      p.key.tickSpacing.val ≠ 0) ∨
      FiledOther p w

/-- **The base**: at the end of block `posmFreshAt` the invariant holds for every position of the
position manager, since none holds liquidity (`ManagerEmptyForPosmAt`). -/
theorem mintInv_base {hist : History} {posmFreshAt : Nat} (empty : ManagerEmptyForPosmAt hist posmFreshAt)
    (key : PoolKey) (lo hi : TickIndex) (t : U256) :
    ∃ inHist : posmFreshAt < hist.runs.length,
      MintInv hist t ⟨key, Posm.addr, lo, hi, t⟩ (stateWorld hist.runs[posmFreshAt].post.state) := by
  obtain ⟨inHist, zero⟩ := empty
  exact ⟨inHist, fun nonzero => absurd (zero key lo hi t) nonzero⟩

/-- **The invariant reads only the two contracts' storage** (the form `block_books` asks). -/
theorem mintInv_respect (hist : History) (t : U256) (p : Pos) : BooksRespect (MintInv hist t p) := by
  intro w w' same inv nonzero
  have liq : positionLiquidity w' p = positionLiquidity w p := by
    unfold positionLiquidity
    rw [same.2]
  rw [liq] at nonzero
  unfold FiledOther Posm.poolKeyPre
  rw [same.owner, same.position, same.info, same.filedUnder]
  exact inv nonzero

/-- **At an unowned token with no other key filed for good under `p`'s prefix, the invariant makes
the position empty.** -/
theorem liquidity_zero_of_mintInv {hist : History} {t : U256} {p : Pos} {w : World} (inv : MintInv hist t p w)
    (unowned : Lp.owner w t = 0) (notOther : ¬ FiledOther p w) : positionLiquidity w p = 0 :=
  Classical.byContradiction fun nonzero =>
    (inv nonzero).elim (fun named => named.1 unowned) notOther

/-- **The single-token invariant where a kept request of the position manager starts**: for a
history under the manager's forks with both contracts in place, the manager empty under the position
manager at the end of block `posmFreshAt`, no call reaching the position manager from the zero
address in any block after `posmFreshAt`, a token `t` under the headline's hash premise for the
position its record names in some world `read`, that position being `⟨key, Posm.addr, lo, hi, t⟩`
and the record's id bits there those of `key`'s pool id,
and a kept call of a block after the reading that runs the position manager's code with an action
request (either entry) from a nonzero sender: the invariant for `t` and that position holds where
the call starts.

`[antecedent]`: the history carry of `MintInv` (see the module doc). A request entered while the
position manager is locked reverts, so no kept request starts inside a burn's manager call, where
the invariant is broken between the burn's clearing stores and the manager's update. A request from
the zero address leaves the lock clear (the locker stored is the sender), which is why the
`NoCallFromZero` premise is taken (master decision 2026-12-12). -/
def MintInvCarried : Prop :=
  ∀ (hist : History) (freshAt posmFreshAt readAt : Nat), UnderManagerForks hist →
    ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    ManagerEmptyForPosmAt hist posmFreshAt →
    (∀ blk ∈ hist.runs.drop (posmFreshAt + 1), NoCallFromZero (blockDid blk)) →
    ∀ (read : World) (t : U256), PositionSlotsApart hist read t (Lp.owner read t) →
    ∀ (key : PoolKey) (lo hi : TickIndex), Lp.position read t = ⟨key, Posm.addr, lo, hi, t⟩ →
    bits (Posm.info read t) 56 200 = bits key.id 56 200 →
    ∀ blk ∈ hist.runs.drop (readAt + 1), ∀ (made : Call) (inside : List Item) (after : World),
    Item.call made inside after ∈ everywhere (blockDid blk) → Lp.RunsPosm made.message.context →
    ∀ (entry : Headline.Entry) (acts : List PosmAction),
    made.message.context.calldata = actionsRequest entry acts →
    succeeded made.result = true → sentBy made ≠ 0 →
    MintInv hist t ⟨key, Posm.addr, lo, hi, t⟩ made.start

/-! ## 2. The manager words from a request's start to its liquidity call -/

/-- **From a request's start to its liquidity call, a position's manager words stay**, for a kept
request with one action up to a mint (`a.code ≤ 0x02`) and a payment that only settles, carried to
the position manager in a block after the reading by a nonzero sender, and a position `p` of the
position manager under the manager's hash premise: the request's liquidity call `c` (alone among the
request's liquidity calls) is sent in a world, and starts in a world, with `p`'s words as where the
request starts. The words half of `request_isolated_own`, which asks `a.code ≤ 0x01` only for the
record. -/
theorem request_posWords_before {hist : History} {freshAt posmFreshAt readAt : Nat}
    (forks : UnderManagerForks hist) (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    (rounds : LiquidityRoundCalls) {pay : Payment} (settles : pay.Settles) {a : PosmAction}
    (low2 : a.code.toNat ≤ 0x02) (entry : Entry)
    (short : (actionsRequest entry (pay.before ++ a :: pay.after)).length < 2 ^ 32)
    {blk : Block.Run hist.cfg} (member : blk ∈ hist.runs.drop (readAt + 1))
    {made : Call} {inside : List Item} {after : World}
    (hm : Item.call made inside after ∈ everywhere (blockDid blk))
    (posm : Lp.RunsPosm made.message.context)
    (request : made.message.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after))
    (kept : succeeded made.result = true) (nonzero : sentBy made ≠ 0) {p : Pos}
    (owner : p.owner = Posm.addr) (apartM : ManagerApartIn (blockDid blk) p) :
    ∃ (A : Frame.Run.Node) (i : Nat) (c : RanAt A i),
      liquidityCallsIn (.call made inside after) = [⟨c.made, did c.child, c.state.world⟩] ∧
      PosWordsAs p made.start c.made.start := by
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
  have common : ∀ G, ReachedFrame (blockDid blk) made inside after G →
      G.start.context.recipient = Posm.addr ∧ senderOf G ≠ 0 ∧
      G.start.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after) ∧
      liquidityCallsIn (.call made inside after) = ownLiq G := by
    intro G reached
    refine ⟨by rw [← reached.context]; exact posm.1, by unfold senderOf; rw [← reached.context]; exact nonzero,
      by rw [← reached.context]; exact request, ?_⟩
    rw [liquidityCallsIn_posm posm, reached.insideEq]
    rfl
  -- the call's own entry keeps the manager's words
  have toStart : ∀ {L : List Item} {A : Frame.Run.Node} {i : Nat} (c : RanAt A i), ScopeFrame L A →
      PosWordsAs p made.start (nodeWorldN c.node) → PosWordsAs p made.start c.made.start :=
    fun c scope words j lt =>
      ((callRan_entry_words (n := c.node) rfl (scope.managerCoded c.node_mem)).1 _).trans (words j lt)
  cases entry with
  | withoutUnlock =>
    obtain ⟨G, reached⟩ := reach made inside after hm (.inr posm.1) kept
    obtain ⟨recipient, nonzeroG, requestG, liqG⟩ := common G reached
    have frame := reached.scope.posmFrame recipient
    have sel : entrySelector G = selModifyLiquiditiesWithoutUnlock := by
      unfold entrySelector
      rw [requestG, actionsRequest,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
    have shortG : G.start.context.calldata.length < 2 ^ 32 := by rw [requestG]; exact short
    have heldAll := shell_lockHeld runs reached.scope recipient
      (by rw [sel]; exact List.mem_cons_of_mem _ List.mem_cons_self) nonzeroG
    obtain ⟨i, c, -, -, -, -, -, own, only⟩ :=
      action_spine rounds runs callsBack reached.scope frame reached.finished settles low2 (.inl requestG)
        shortG nonzeroG heldAll
    refine ⟨G, i, c, liqG.trans own, toStart c reached.scope ?_⟩
    rw [reached.start]
    exact action_prefix_posWords runs callsBack nonzeroG owner apartM reached.scope recipient
      (fun d keptD => withoutUnlock_child_quiet runs reached.scope recipient sel nonzeroG d keptD) c only
  | unlocking deadline =>
    obtain ⟨G, reached, frame, i, u, uRecipient, uCaller, uData, uKept, uDone, uScope, uFrame, j, cb,
      cbRecipient, -, -, cbData, cbKept, cbDone, cbScope, cbFrame⟩ :=
      request_reached forks placed member hm posm kept request
    obtain ⟨recipient, nonzeroG, requestG, liqG⟩ := common G reached
    have sel : entrySelector G = selModifyLiquidities := by
      unfold entrySelector
      rw [requestG, actionsRequest, List.append_assoc, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
    have ctxU : u.childNode.start.context = u.f.message.context := enter_run_context u.entered
    have ctxA : cb.childNode.start.context = cb.f.message.context := enter_run_context cb.entered
    have dataA : cb.childNode.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after) := by
      rw [ctxA]; exact cbData
    have shortA : cb.childNode.start.context.calldata.length < 2 ^ 32 := by
      rw [dataA]
      simp only [actionsRequest, callbackRequest, List.length_append, List.length_drop, wordOf,
        U256.length_toBytes] at short ⊢
      omega
    have held := shell_lockHeld runs reached.scope recipient (by rw [sel]; exact List.mem_cons_self) nonzeroG
    have heldAll : ∀ x ∈ everywhere (did cb.childNode.run), HeldSeen (senderOf G) x := fun x mem =>
      held x (u.child_mem uKept x (cb.child_mem cbKept x mem))
    obtain ⟨k, c, -, -, -, -, -, own, only⟩ :=
      action_spine rounds runs callsBack cbScope cbFrame cbDone settles low2 (.inr dataA) shortA nonzeroG heldAll
    have uNotMine : ¬ ByPosmToManager selModifyLiquidity u.made := by
      intro h
      have h2 : calldataSelector (unlockRequest (pay.before ++ a :: pay.after)) = selModifyLiquidity := by
        rw [← uData]; exact h.2.2
      rw [unlockRequest, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])] at h2
      exact absurd h2 (by decide +kernel)
    have uOurs : Lp.Ours u.f.message.context := .inl ⟨uRecipient, by rw [← ctxU]; exact uFrame.code⟩
    have cbNotMine : ¬ ByPosmToManager selModifyLiquidity cb.made := fun h =>
      CarryFrm.manager_ne_posm (h.2.1.symm.trans cbRecipient)
    have cbOurs : Lp.Ours cb.f.message.context := .inr ⟨cbRecipient, by rw [← ctxA]; exact cbFrame.code⟩
    have dataU : u.childNode.start.context.calldata = unlockRequest (pay.before ++ a :: pay.after) := by
      rw [ctxU]; exact uData
    have liq : ownLiq G = ownLiq cb.childNode := by
      rw [ownLiq_of_onlySpawn u (modify_onlySpawn sel frame reached.scope.facts.frameSized_core u.node_mem
          u.nodeSpawn), liqHere_hop u uNotMine uOurs uKept,
        ownLiq_of_onlySpawn cb (unlock_onlySpawn uFrame uDone uScope.facts.frameSized_core dataU cb.node_mem
          cb.nodeSpawn), liqHere_hop cb cbNotMine cbOurs cbKept]
    have mgrM : u.childNode.start.context.recipient = manager := by rw [ctxU]; exact uRecipient
    have finM : Frame.rawFinished u.childNode.exit = true := uDone
    have entryM : entrySelector u.childNode = selUnlockSent := by
      unfold entrySelector
      rw [dataU, unlockRequest, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
    have otherM : u.childNode.start.context.recipient ≠ Posm.addr := by
      rw [mgrM]; exact CarryFrm.manager_ne_posm
    have heldU : locker (nodeWorldN u.node) = senderOf G :=
      modify_unlockCalls sel frame reached.scope.facts.frameSized_core u.node _ u.node_mem u.nodeSpawn
    have heldM : locker (nodeWorldN cb.node) = senderOf G := by
      have keptL := (scope_lock posmFrameRules runs u.childNode uScope).2.2 otherM cb.node cb.node_mem
      exact keptL.trans ((u.locker_entered reached.scope).trans heldU)
    have heldF : locker (nodeWorldN cb.childNode) = senderOf G := (cb.locker_entered uScope).trans heldM
    have recipientA : cb.childNode.start.context.recipient = Posm.addr := by rw [ctxA]; exact cbRecipient
    have entryA : entrySelector cb.childNode = selCallbackEntry := by
      unfold entrySelector
      rw [dataA, callbackRequest, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
    have inR := quietPrefix_posWords (p := p)
      (u.modifyFirstCall reached.scope recipient sel).1 (posm_next_posWords reached.scope recipient)
    have enterM : PosWordsAs p (nodeWorldN u.node) u.childNode.start.state.world :=
      fun _ _ => (callRan_entry_words (n := u.node) rfl (reached.scope.managerCoded u.node_mem)).1 _
    have inM := quietPrefix_posWords (p := p)
      (unlock_call_quietPrefix uScope mgrM entryM finM cb)
      (manager_next_posWords owner apartM uScope mgrM finM
        (fun selM => absurd (entryM.symm.trans selM) (by decide +kernel)))
    have enterA : PosWordsAs p (nodeWorldN cb.node) cb.childNode.start.state.world :=
      fun _ _ => (callRan_entry_words (n := cb.node) rfl (uScope.managerCoded cb.node_mem)).1 _
    have inA := action_prefix_posWords runs callsBack nonzeroG owner apartM cbScope recipientA
      (fun d keptD => callback_child_quiet runs nonzeroG cbScope recipientA entryA heldF d keptD) c only
    refine ⟨cb.childNode, k, c, liqG.trans (liq.trans own), toStart c cbScope ?_⟩
    rw [reached.start]
    exact ((((inR.trans' enterM).trans' inM).trans' enterA).trans' inA)

end Blanc.V4.Proof

import Blanc.Composition.Uniswap.V4.Proof.WithdrawalSubscribedPosition

/-!
# The world a subscribed withdrawal's removal leg starts in

The subscribed bundle runs `unsubscribe(t)` and then the removal request (`Lp.FirstLeg`). The
removal starts in the world `st2.world` that `unsubscribe(t)` leaves: `world2` (its two stores,
the record's flag byte and the subscriber word cleared), or the world after its notification of
the subscriber, which started in `world2`.

* `Lp.firstLeg_notified`: that disjunction, with the notification among the two contracts' calls
  in the transaction's call (`Lp.firstLeg_call_attempt`).
* `Lp.firstLeg_kept`: the one place the subscriber's conduct is used: across a notification to
  outside code the position is kept (`subscriberKept`, `SamePosition`) and the position manager's
  lock word stays clear (`subscriberLock`); across one to either contract both hold by its code.
* `Lp.firstLeg_parts`: at the removal's start the position, its owner and its liquidity are those
  where the transaction's call started, the position has no subscriber, and no request is in
  progress there if none was where the call started.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4 Headline Proof
open PositionManager.GasUnsubscribe (NotifyMade notify_packet world1 world2 world2_info)

/-! ### `unsubscribe(t)`'s two stores -/

/-- The record word with its flag byte cleared has no flag. -/
theorem flagCleared_low (x : U256) :
    bits (U256.and 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00 x).toNat 0 8 =
      0 := by
  unfold bits
  rw [U256.toNat_and, Nat.pow_zero, Nat.div_one]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.zero_testBit]
  by_cases h : i < 8
  · have low : (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00 : U256).toNat.testBit i =
        false := by
      rw [show (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00 : U256).toNat =
        (2 ^ 248 - 1) * 2 ^ 8 from by decide +kernel, Nat.testBit_mul_two_pow]
      simp only [show ¬ 8 ≤ i by omega, decide_false, Bool.false_and]
    simp only [h, decide_true, low, Bool.false_and, Bool.true_and]
  · simp only [h, decide_false, Bool.false_and]

/-- The position manager's words other than the two `unsubscribe(t)` stores are kept by them. -/
theorem sload_world2_other {W : World} {ctx : CallContext} {v : PositionManager.GasUnsubscribe.Vals}
    (hrec : ctx.recipient = Posm.addr) {k : Nat} (width : k < 2 ^ 256)
    (ne7 : k ≠ (keccakTwoWords v.t 0x7).toNat) (ne9 : k ≠ (keccakTwoWords v.t 0x9).toNat) :
    sload Posm.addr (world2 W ctx v) k = sload Posm.addr W k := by
  have ne (q : U256) (h : k ≠ q.toNat) : k.toU256 ≠ q := by
    intro e
    apply h
    rw [← e, U256.toNat_toU256_of_lt width]
  unfold sload world2 world1 sstoreWorld
  dsimp only
  rw [hrec, State.setStorageValue_get_self, Storage.get_set_ne _ (ne _ ne7).symm,
    State.setStorageValue_get_self, Storage.get_set_ne _ (ne _ ne9).symm]

/-- Another account's words are kept by `unsubscribe(t)`'s stores. -/
theorem sload_world2_account {W : World} {ctx : CallContext} {v : PositionManager.GasUnsubscribe.Vals}
    (hrec : ctx.recipient = Posm.addr) {a : Address} (ha : a ≠ Posm.addr) (k : Nat) :
    sload a (world2 W ctx v) k = sload a W k := by
  unfold sload world2 world1 sstoreWorld
  dsimp only
  rw [hrec, State.setStorageValue_get_ne _ (Ne.symm ha), State.setStorageValue_get_ne _ (Ne.symm ha)]

/-- Every account's code is kept by `unsubscribe(t)`'s stores. -/
theorem getCode_world2 (W : World) (ctx : CallContext) (v : PositionManager.GasUnsubscribe.Vals)
    (a : Address) : (world2 W ctx v).state.getCode a = W.state.getCode a := by
  unfold world2 world1 sstoreWorld
  dsimp only
  by_cases same : ctx.recipient = a
  · subst same
    unfold State.getCode
    rw [State.setStorageValue_get_self, State.setStorageValue_get_self]
  · unfold State.getCode
    rw [State.setStorageValue_get_ne _ same, State.setStorageValue_get_ne _ same]

/-- `unsubscribe(t)`'s stores leave the transient words, so no request is in progress after them
when none was before. -/
theorem noRequest_world2 (W : World) (ctx : CallContext) (v : PositionManager.GasUnsubscribe.Vals) :
    Lp.NoRequest (world2 W ctx v) = Lp.NoRequest W := rfl

/-! ### Across the first leg -/

/-- **The one place the subscriber's conduct is used.** Where the bundle's frame, run by the code of a
call `root` of the two contracts (`R`), reaches its second `DELEGATECALL` (`Lp.FirstLeg`), in the
world `st2` the actual prefix `P` leaves:
`unsubscribe(t)` ran in a context `c1` of the position manager, the record word where the frame
starts is `v.info`, and from `world2` (its two stores) to `st2` the position is kept and the
position manager's lock word stays clear. `unsubscribe(t)` stops in `world2`, or in the world after
its notification, which started in `world2` and is among the two contracts' calls in the
transaction's call (`Lp.firstLeg_call_attempt`). Across a notification to outside code the
position is kept and the lock word stays clear by `subscriberKept` and `subscriberLock`, and across
one to either contract by its code (`Lp.notifyOurs_samePosition`, `Lp.notifyOurs_noRequest`). -/
theorem Lp.firstLeg_kept {ctx : CallContext} {s st2 : Frame.State} {r : Frame.Running}
    {e : Except Fault Frame.Exit} (R : Frame.Run r (.exit e)) (hr : r = ⟨0, ctx, s⟩)
    {root : CallMade} (rinside : root.inside = tried R) (ours : Lp.Ours root.call.message.context)
    {t : U256} {v : PositionManager.GasUnsubscribe.Vals}
    {P : Frame.Run.Prefix ⟨0, ctx, s⟩ ⟨0x1be1, ctx, st2⟩}
    (leg : Lp.FirstLeg ctx s v st2 P)
    (subscriberKept : ∀ c ∈ callsAmong (ownCalls [root.attempt]),
      ¬ Lp.Ours c.call.message.context → SamePosition t c.call.start c.after)
    (subscriberLock : ∀ c ∈ callsAmong (ownCalls [root.attempt]),
      ¬ Lp.Ours c.call.message.context → Lp.NoRequest c.call.start → Lp.NoRequest c.after) :
    ∃ c1 : CallContext, c1.recipient = Posm.addr ∧
      (Jaune.State.get s.world.state Posm.addr).storage.get (keccakTwoWords v.t 0x9) = v.info ∧
      SamePosition t (world2 s.world c1 v) st2.world ∧
      (Lp.NoRequest (world2 s.world c1 v) → Lp.NoRequest st2.world) := by
  obtain ⟨st1, p1, f1, pend1, pc1, cr1, out1, rs1, spawn1, ent1, run1, hr1, p12, hP, -, -,
    -, -, -, rec1, code1, -, rsWorld, -, info1, st2rs, kept1⟩ := leg
  refine ⟨f1.message.context, rec1, info1, ?_⟩
  rw [st2rs, rsWorld]
  rcases kept1 with atWorld2 | ⟨made, inside, listed, notify, start⟩
  · rw [atWorld2]
    exact ⟨samePosition_refl t _, id⟩
  · obtain ⟨c, mem, hcall, hafter⟩ := Lp.firstLeg_call_attempt R hr rinside ours hP
      (.inr ⟨rec1, code1⟩) listed
    obtain ⟨s', m1, grant, access, -, msg, -⟩ := id notify
    have kept : SamePosition t c.call.start c.after := by
      by_cases ours : Lp.Ours c.call.message.context
      · rw [hcall] at ours ⊢
        rw [hafter]
        exact Lp.notifyOurs_samePosition t notify ours
          (tried_call_after run1 listed (by rw [msg]; rfl) (by rw [msg]; rfl))
      · exact subscriberKept c mem ours
    have lock : Lp.NoRequest c.call.start → Lp.NoRequest c.after := by
      by_cases ours : Lp.Ours c.call.message.context
      · rw [hcall] at ours ⊢
        rw [hafter]
        exact Lp.notifyOurs_noRequest notify ours
          (tried_call_ends run1 listed (by rw [msg]; rfl) (by rw [msg]; rfl))
      · exact subscriberLock c mem ours
    rw [← hafter, ← start, ← hcall]
    exact ⟨kept, lock⟩

/-- **The owner's slot is apart from `unsubscribe(t)`'s two stores**, from the position manager's
hash premise for the position as read. -/
theorem Lp.ownerSlot_apart {hist : History} {wr : World} {t : U256} {a : Address}
    {run : List Item} (apart : PosmSlotsApart hist wr t a run) :
    keccakTwoWords t 0x2 ≠ keccakTwoWords t 0x7 ∧ keccakTwoWords t 0x2 ≠ keccakTwoWords t 0x9 := by
  have sep := (hashSlotsApart_of_spacing (tracked := Posm.listedPre wr t a) apart.1 apart.2
    (fun x m => List.mem_append_right _ (List.mem_append_left _ m))).1
  have m2 : Posm.tokenPre t 2 ∈ Posm.listedPre wr t a := by
    simp only [Posm.listedPre, Posm.tokenPreimages, Posm.ownerOfBase, List.mem_cons, true_or]
  have m7 : Posm.tokenPre t 7 ∈ Posm.listedPre wr t a := by
    simp only [Posm.listedPre, Posm.tokenPreimages, Posm.subscriberBase, List.mem_cons, true_or, or_true]
  have m9 : Posm.tokenPre t 9 ∈ Posm.listedPre wr t a := by
    simp only [Posm.listedPre, Posm.tokenPreimages, Posm.infoBase, List.mem_cons, true_or, or_true]
  have off0 : (0 : Nat) ∈ slotOffsets := by decide
  have tokNe (b c : Nat) (h : (wordOf b) ≠ (wordOf c)) : Posm.tokenPre t b ≠ Posm.tokenPre t c := by
    rw [Posm.tokenPre_eq, Posm.tokenPre_eq]
    intro e
    exact h (by
      have := List.append_cancel_left e
      unfold wordOf at this ⊢
      exact this)
  have s2 : hashSlot (Posm.tokenPre t 2) 0 = (keccakTwoWords t 0x2).toNat := Posm.tokenSlot_eq t 2
  have s7 : hashSlot (Posm.tokenPre t 7) 0 = (keccakTwoWords t 0x7).toNat := Posm.tokenSlot_eq t 7
  have s9 : hashSlot (Posm.tokenPre t 9) 0 = (keccakTwoWords t 0x9).toNat := Posm.tokenSlot_eq t 9
  exact ⟨fun e => tokNe 2 7 (by decide +kernel) (sep _ m2 _ m7 0 off0 0 off0 (by rw [s2, s7, e])).1,
    fun e => tokNe 2 9 (by decide +kernel) (sep _ m2 _ m9 0 off0 0 off0 (by rw [s2, s9, e])).1⟩

/-- **The removal leg's start world**, for any call `root` of the two contracts whose code ran the
bundle's frame (`R`): where the frame reaches its second `DELEGATECALL` (`Lp.FirstLeg`,
`v.t = held.t`), in the world `st2` the actual prefix `P` leaves, the position, its owner and its
liquidity are those where the frame started, the position has no subscriber, and no request is in
progress if none was where the frame started. From the position manager's hash premise for the
position as read in `wr`, whose record matches the frame's start (`record`), `unsubscribe(t)`'s two
stores (`world2`), and across its notification `Lp.firstLeg_kept`. -/
theorem Lp.firstLeg_parts_of {hist : History} {held : Holding} {wr : World} {a : Address}
    {hashed : List Item} {ctx : CallContext} {s st2 : Frame.State} {r : Frame.Running}
    {e : Except Fault Frame.Exit} (R : Frame.Run r (.exit e)) (hr : r = ⟨0, ctx, s⟩)
    {root : CallMade} (rinside : root.inside = tried R) (ours : Lp.Ours root.call.message.context)
    (apartAt : PosmSlotsApart hist wr held.t a hashed)
    (record : Posm.info s.world held.t / 2 ^ 8 = Posm.info wr held.t / 2 ^ 8)
    {v : PositionManager.GasUnsubscribe.Vals} {P : Frame.Run.Prefix ⟨0, ctx, s⟩ ⟨0x1be1, ctx, st2⟩}
    (leg : Lp.FirstLeg ctx s v st2 P) (ht : v.t = held.t)
    (subscriberKept : ∀ c ∈ callsAmong (ownCalls [root.attempt]),
      ¬ Lp.Ours c.call.message.context → SamePosition held.t c.call.start c.after)
    (subscriberLock : ∀ c ∈ callsAmong (ownCalls [root.attempt]),
      ¬ Lp.Ours c.call.message.context → Lp.NoRequest c.call.start → Lp.NoRequest c.after) :
    Lp.position st2.world held.t = Lp.position s.world held.t ∧
      Lp.owner st2.world held.t = Lp.owner s.world held.t ∧
      Lp.liquidity st2.world held.t = Lp.liquidity s.world held.t ∧
      Lp.hasSubscriber st2.world held.t = false ∧ (Lp.NoRequest s.world → Lp.NoRequest st2.world) := by
  obtain ⟨c1, rec1, info1, kept, lock⟩ :=
    Lp.firstLeg_kept R hr rinside ours leg subscriberKept subscriberLock
  obtain ⟨apart97, filed⟩ := Lp.unsubscribeSlots_apart apartAt record
  obtain ⟨apart27, apart29⟩ := Lp.ownerSlot_apart apartAt
  have position2 : Lp.position (world2 s.world c1 v) held.t = Lp.position s.world held.t :=
    Lp.position_world2 rec1 ht (by rw [← ht]; exact info1) apart97 filed
  have toNatNe {x y : U256} (h : x ≠ y) : x.toNat ≠ y.toNat := fun e => h (U256.toNat_inj _ _ e)
  have owner2 : Lp.owner (world2 s.world c1 v) held.t = Lp.owner s.world held.t := by
    unfold Lp.owner
    rw [show Posm.ownerOfBase = (2 : U256).toNat from rfl, Posm.tokenSlot_eq,
      sload_world2_other rec1 (U256.toNat_lt _) (by rw [ht]; exact toNatNe apart27)
        (by rw [ht]; exact toNatNe apart29)]
  have liquidity2 : Lp.liquidity (world2 s.world c1 v) held.t = Lp.liquidity s.world held.t := by
    unfold Lp.liquidity positionLiquidity
    rw [position2, sload_world2_account rec1 (by decide +kernel)]
  have subscriber2 : Lp.hasSubscriber (world2 s.world c1 v) held.t = false := by
    unfold Lp.hasSubscriber
    rw [Posm.info_eq]
    unfold Posm.word
    rw [← rec1, ← ht, world2_info _ _ _ (by rw [ht]; exact apart97), flagCleared_low]
    decide
  refine ⟨kept.2.1.trans position2, kept.1.trans owner2, kept.2.2.1.trans liquidity2,
    kept.2.2.2.2.1.trans subscriber2, fun none => lock ?_⟩
  rw [noRequest_world2]
  exact none

/-- **The removal leg's start world, in the transaction**: `Lp.firstLeg_parts_of` for the
transaction's own call, the position as read at a block's end carried to where the call starts by
integrity's `same`, and the hash premise `certain`. -/
theorem Lp.firstLeg_parts {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {landing : BlockInProgress hist} {execution : TopLevel.Execution}
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (certain : CertainThroughout hist readAt landing execution held)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) execution.running.state.world)
    {s st2 : Frame.State} {v : PositionManager.GasUnsubscribe.Vals}
    (hrun : execution.running = ⟨0, execution.frame.message.context, s⟩)
    (posm : Lp.RunsPosm execution.frame.message.context)
    {P : Frame.Run.Prefix ⟨0, execution.frame.message.context, s⟩
      ⟨0x1be1, execution.frame.message.context, st2⟩}
    (leg : Lp.FirstLeg execution.frame.message.context s v st2 P) (ht : v.t = held.t)
    (subscriberKept : ∀ c ∈ callsAmong (ownCalls [attempt execution]),
      ¬ Lp.Ours c.call.message.context → SamePosition held.t c.call.start c.after)
    (subscriberLock : ∀ c ∈ callsAmong (ownCalls [attempt execution]),
      ¬ Lp.Ours c.call.message.context → Lp.NoRequest c.call.start → Lp.NoRequest c.after) :
    let W := execution.running.state.world
    Lp.position st2.world held.t = Lp.position W held.t ∧ Lp.owner st2.world held.t = Lp.owner W held.t ∧
      Lp.liquidity st2.world held.t = Lp.liquidity W held.t ∧
      Lp.hasSubscriber st2.world held.t = false ∧ (Lp.NoRequest W → Lp.NoRequest st2.world) := by
  dsimp only
  obtain ⟨-, ⟨inHist, -⟩, -, -⟩ := read
  have startW : execution.running.state.world = s.world := by rw [hrun]
  have samePos := same inHist
  rw [startW] at samePos ⊢
  exact Lp.firstLeg_parts_of (root := topCall execution) (wr := stateWorld hist.runs[readAt].post.state)
    (held := held) execution.run hrun rfl (.inr posm)
    (certain.2 inHist).2 samePos.2.2.2.2.2.2 leg ht subscriberKept subscriberLock

/-- **Code persists across the first leg**: an account's nonempty code where the transaction's call
starts is its code where the bundle's frame reaches its second `DELEGATECALL`
(`code_tried_calls`). -/
theorem Lp.firstLeg_code {execution : TopLevel.Execution} {s st2 : Frame.State}
    (hrun : execution.running = ⟨0, execution.frame.message.context, s⟩)
    (P : Frame.Run.Prefix ⟨0, execution.frame.message.context, s⟩
      ⟨0x1be1, execution.frame.message.context, st2⟩)
    {a : Address} {code : ByteArray} (hsize : code.size ≠ 0)
    (hc : execution.running.state.world.state.getCode a = code) :
    st2.world.state.getCode a = code := by
  rw [hrun] at hc
  exact (code_tried_calls hsize P hc (fun _ h => by cases h)).1 _ rfl

/-- **The join's premises where the removal leg starts**, at `W1` over seeds `S`, with `W0` the
world the bundle's frame starts in: both contracts' code; the position as read, its owner the
holder, at least the amount, its words apart, no subscriber, no request in progress (given none in
`W0`); the books; the tracked words; the join's seeds apart; the token and currency 0 at the
callback's world; and the currencies' code at `W1`. -/
def Lp.LegJoinPremises (books : RuleBooks) (held : Holding) (ask : Ask) (W0 W1 : World)
    (S : List Bytes) : Prop :=
  let B := books.forCurrency1
  (W1.state.getCode manager = managerCode ∧ W1.state.getCode Posm.addr = Posm.code) ∧
  (Lp.poolKey W1 held.t = held.pool ∧ Lp.NoRemovalHook (Lp.poolKey W1 held.t) ∧
    Lp.ApprovedOrOwner W1 held.owner held.t ∧ ask.amount ≤ Lp.liquidity W1 held.t ∧
    0 < Lp.liquidity W1 held.t ∧ Lp.WordsApart W1 held.t ∧ Lp.hasSubscriber W1 held.t = false ∧
    (Lp.NoRequest W0 → Lp.NoRequest W1)) ∧
  held.pool.currency1 = B.token.addr ∧
  (B.token.addr ≠ manager ∧ B.token.addr ≠ Posm.addr) ∧
  (held.pool.currency0 ≠ 0 → held.pool.currency0 ≠ manager ∧ held.pool.currency0 ≠ Posm.addr) ∧
  held.pool.currency0.toU256.toNat < held.pool.currency1.toU256.toNat ∧
  ((∃ Gh, RelOn S W1 Gh) ∧ (∀ pre ∈ (Lp.position W1 held.t).readPre, pre ∈ S) ∧
    LockFactsOn S W1 ∧ PreApart (S ++ constantPres) ∧ Locked W1 ∧
    (B.token.balance W1 manager < 2 ^ 127 →
      (held.pool.currency0 ≠ 0 → books.forCurrency0.token.balance W1 manager < 2 ^ 127) →
      ∀ i : Fin 2, Lp.owed W1 held.t ask.amount i < 2 ^ 127)) ∧
  (deltaPre Posm.addr (Lp.poolKey W1 held.t).currency0 ∈ S ∧
    deltaPre Posm.addr (Lp.poolKey W1 held.t).currency1 ∈ S ∧
    bitmapPre (Lp.poolKey W1 held.t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position W1 held.t).lo.val)
        (PoolManager.intW (Lp.poolKey W1 held.t).tickSpacing.val)).toInt ∈ S ∧
    bitmapPre (Lp.poolKey W1 held.t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position W1 held.t).hi.val)
        (PoolManager.intW (Lp.poolKey W1 held.t).tickSpacing.val)).toInt ∈ S) ∧
  PreApart (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr] ++
    constantPres) ∧
  (∀ a, (∀ b ∈ B.token.reads ++ B.allowanceReads,
      manager ≠ b ∧ (Lp.callbackWorld W1 a).state.Protected b) ∧
    TokenState (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr])
      B.token 0 (Lp.callbackWorld W1 a) 0 ∧
    (∀ s, B.allowance (Lp.callbackWorld W1 a) manager s = 0) ∧
    ((Lp.callbackWorld W1 a).state.get B.token.addr).code.size ≠ 0 ∧
    Lp.FirstAt held.pool.currency0 books.forCurrency0
      (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr]) 0 0
      (Lp.callbackWorld W1 a)) ∧
  ((W1.state.getCode B.token.addr).size ≠ 0 ∧
    getDelegatedCodeAddress (W1.state.getCode B.token.addr) = none) ∧
  (held.pool.currency0 ≠ 0 → (W1.state.getCode held.pool.currency0).size ≠ 0 ∧
    getDelegatedCodeAddress (W1.state.getCode held.pool.currency0) = none)

/-- **The join's premises where the removal leg starts, from its parts**: the position at `W1`
(as read, owned by the holder, holding at least the amount, no subscriber), the books at `W1`
over the seeds `S`, which list the position's words (a ghost, the position listed, the lock facts, the seeds apart, the manager
locked, the currencies in order, what is owed fitting, the token and currency 0 at the callback's
world), the currencies' conduct (`behave`, for their read accounts), and every nonempty
non-delegating code of the history's end held at `W1` (`codeAt`). -/
theorem Lp.legJoinPremises_of {hist : History} {freshAt : Nat} {landing : BlockInProgress hist}
    {c : CallTried} {books : RuleBooks} {held : Holding} {ask : Ask} {depth : Nat} {plain : Prop}
    {W0 W1 : World} {S : List Bytes}
    (behave : CurrenciesBehave books hist freshAt landing c held ask depth plain)
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (hmgr1 : W1.state.getCode manager = managerCode) (hposm1 : W1.state.getCode Posm.addr = Posm.code)
    (quiet1 : Lp.NoRemovalHook (Lp.poolKey W1 held.t))
    (ownerW1 : Lp.owner W1 held.t = held.owner) (ownerNZ : held.owner ≠ 0)
    (hpart1 : ask.amount ≤ Lp.liquidity W1 held.t) (holds1 : 0 < Lp.liquidity W1 held.t)
    (unsubscribed : Lp.hasSubscriber W1 held.t = false) (noRequest : Lp.NoRequest W0 → Lp.NoRequest W1)
    (words : ∀ x ∈ Lp.positionWords W1 held.t, x ∈ S)
    (pool : Lp.poolKey W1 held.t = held.pool) (rel : ∃ Gh, RelOn S W1 Gh)
    (listed : ∀ pre ∈ (Lp.position W1 held.t).readPre, pre ∈ S) (facts : LockFactsOn S W1)
    (preApart : PreApart (S ++ constantPres)) (locked : Locked W1)
    (ordered : 0 < Lp.liquidity W1 held.t →
      held.pool.currency0.toU256.toNat < held.pool.currency1.toU256.toNat)
    (owedFits : books.forCurrency1.token.balance W1 manager < 2 ^ 127 →
      (held.pool.currency0 ≠ 0 → books.forCurrency0.token.balance W1 manager < 2 ^ 127) →
      0 < Lp.liquidity W1 held.t →
      ∀ x ≤ Lp.liquidity W1 held.t, ∀ i : Fin 2, Lp.owed W1 held.t x i < 2 ^ 127)
    (tokenAt : ∀ a, TokenState S books.forCurrency1.token 0 (Lp.callbackWorld W1 a) 0 ∧
      (∀ s, books.forCurrency1.allowance (Lp.callbackWorld W1 a) manager s = 0) ∧
      if held.pool.currency0 = 0 then totalEther (Lp.callbackWorld W1 a).state < 2 ^ 127
      else TokenState S books.forCurrency0.token 0 (Lp.callbackWorld W1 a) 0 ∧
        ∀ s, books.forCurrency0.allowance (Lp.callbackWorld W1 a) manager s = 0)
    (codeAt : ∀ {b : Address}, (hist.now.state.getCode b).size ≠ 0 →
      ¬ isValidDelegation (hist.now.state.getCode b) →
      (W1.state.getCode b).size ≠ 0 ∧ getDelegatedCodeAddress (W1.state.getCode b) = none) :
    Lp.LegJoinPremises books held ask W0 W1 S := by
  let B := books.forCurrency1
  obtain ⟨Gh, rel⟩ := rel
  have side1 : Lp.ApprovedOrOwner W1 held.owner held.t :=
    ⟨fun eq => ownerNZ (ownerW1.symm.trans eq), ownerNZ, .inl ownerW1.symm⟩
  have booked := positionBooked_of_relOn rel listed holds1
  obtain ⟨tracked0, tracked1, lower, upper⟩ :=
    Lp.withdrawalWords_mem words booked
  have firstIn : deltaPre Posm.addr held.pool.currency0 ∈ S := by
    have member := tracked0
    rw [pool] at member
    exact member
  have tokenIn : deltaPre Posm.addr B.token.addr ∈ S := by
    have member := tracked1
    rw [pool, token] at member
    exact member
  -- The token's accounts, from its conduct, and their code at `W1`.
  have tokenSide := behave .token1
  have tokenNonzero : held.pool.currency1 ≠ 0 := by
    rw [token]
    exact books.forCurrency1.token.addr_ne_zero
  simp only [currencyOf, tokenNonzero, ↓reduceIte, RuleBooks.forSide] at tokenSide
  obtain ⟨-, reads, -⟩ := tokenSide
  have tokenApart := reads _ List.mem_cons_self
  have layoutAt : ∀ {B' : RuleBook}, BookReadsApart B' hist → ∀ a,
      (∀ b ∈ B'.token.reads ++ B'.allowanceReads,
        manager ≠ b ∧ (Lp.callbackWorld W1 a).state.Protected b) ∧
      ((Lp.callbackWorld W1 a).state.get B'.token.addr).code.size ≠ 0 := by
    intro B' reads' a
    refine Lp.tokenLayout_of_coded a (fun b member => ⟨(reads' b (List.mem_cons_of_mem _ member)).1.symm,
      ?_⟩) ?_
    · obtain ⟨-, -, size, nd⟩ := reads' b (List.mem_cons_of_mem _ member)
      exact (codeAt size nd).1
    · obtain ⟨-, -, size, nd⟩ := reads' _ List.mem_cons_self
      exact (codeAt size nd).1
  have firstSide (token0 : held.pool.currency0 ≠ 0) :
      books.forCurrency0.token.addr = held.pool.currency0 ∧ BookReadsApart books.forCurrency0 hist := by
    have side := behave .token0
    simp only [currencyOf, token0, ↓reduceIte, RuleBooks.forSide] at side
    exact ⟨side.1, side.2.1⟩
  refine ⟨⟨hmgr1, hposm1⟩,
    ⟨pool, quiet1, side1, hpart1, holds1, Lp.wordsApart_of_books rel listed holds1 preApart lower upper,
      unsubscribed, noRequest⟩, token, ⟨tokenApart.1, tokenApart.2.1⟩, fun token0 => ?_, ordered holds1,
    ⟨⟨Gh, rel⟩, listed, facts, preApart, locked, fun limit limit0 => owedFits limit limit0 holds1 _ hpart1⟩,
    ⟨tracked0, tracked1, lower, upper⟩,
    (Lp.joinSeeds_of_tracked firstIn tokenIn (tokenAt held.owner).1 preApart).2, fun a => ?_,
    codeAt tokenApart.2.2.1 tokenApart.2.2.2, fun token0 => ?_⟩
  · obtain ⟨addr0, reads0⟩ := firstSide token0
    have apart0 := reads0 _ List.mem_cons_self
    rw [addr0] at apart0
    exact ⟨apart0.1, apart0.2.1⟩
  · obtain ⟨state, zero, first⟩ := tokenAt a
    obtain ⟨layout, code⟩ := layoutAt reads a
    refine ⟨layout, (Lp.joinSeeds_of_tracked firstIn tokenIn state preApart).1, zero, code, ?_⟩
    unfold Lp.FirstAt
    by_cases ether : held.pool.currency0 = 0
    · rw [ite_eq_left ether] at first ⊢
      exact lt_trans first (Nat.pow_lt_pow_right (by decide) (by decide))
    · rw [ite_eq_right ether] at first ⊢
      obtain ⟨-, reads0⟩ := firstSide ether
      refine ⟨(layoutAt reads0 a).1, first.1.congr fun x => ⟨fun member => List.mem_append_left _ member,
        fun member => ?_⟩, first.2⟩
      rcases List.mem_append.mp member with member | member
      · exact member
      · rcases List.mem_cons.mp member with rfl | member
        · exact firstIn
        · rcases List.mem_singleton.mp member with rfl
          exact tokenIn
  · obtain ⟨addr0, reads0⟩ := firstSide token0
    have apart0 := reads0 _ List.mem_cons_self
    rw [addr0] at apart0
    exact codeAt apart0.2.2.1 apart0.2.2.2

/-- **The join's premises at the removal leg's start.** Where the bundle's frame reaches its second
`DELEGATECALL` (`Lp.FirstLeg`, `v.t = held.t`), at `W1 := st2.world` over the seeds
`S := Lp.landingSeeds landing execution W1 held.t`, as `Lp.joinPremises_of_headline'` gives them
where the call starts: both contracts' code; the position as read, its owner the holder, at least
the amount, its words apart, no subscriber, no request in progress (given none where the call
started); the books (`Lp.joinBooks_at_notified`, the position kept by `Lp.firstLeg_parts`); the
tracked words; the join's seeds apart; the token and currency 0 at the callback's world; and the
currencies' code at `W1`. -/
theorem Lp.joinPremises_at_notified {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {books : RuleBooks}
    {gasFigure : Lp.GasFigure} {depth : Nat} {plain : Prop}
    (forks : UnderManagerForks hist)
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask depth plain)
    (certain : CertainThroughout hist readAt landing execution held)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) execution.running.state.world)
    {s st2 : Frame.State} {v : PositionManager.GasUnsubscribe.Vals}
    (hrun : execution.running = ⟨0, execution.frame.message.context, s⟩)
    (posm : Lp.RunsPosm execution.frame.message.context)
    (hfork : execution.frame.message.context.block.fork ∈ managerForks)
    {P : Frame.Run.Prefix ⟨0, execution.frame.message.context, s⟩
      ⟨0x1be1, execution.frame.message.context, st2⟩}
    (leg : Lp.FirstLeg execution.frame.message.context s v st2 P) (ht : v.t = held.t)
    (hmgr : execution.running.state.world.state.getCode manager = managerCode)
    (hposm : execution.running.state.world.state.getCode Posm.addr = Posm.code)
    (subscriberKept : ∀ c ∈ callsAmong (ownCalls [attempt execution]),
      ¬ Lp.Ours c.call.message.context → SamePosition held.t c.call.start c.after)
    (subscriberLock : ∀ c ∈ callsAmong (ownCalls [attempt execution]),
      ¬ Lp.Ours c.call.message.context → Lp.NoRequest c.call.start → Lp.NoRequest c.after) :
    let W1 := st2.world
    let S := Lp.landingSeeds landing execution W1 held.t
    let B := books.forCurrency1
    (W1.state.getCode manager = managerCode ∧ W1.state.getCode Posm.addr = Posm.code) ∧
    (Lp.poolKey W1 held.t = held.pool ∧ Lp.NoRemovalHook (Lp.poolKey W1 held.t) ∧
      Lp.ApprovedOrOwner W1 held.owner held.t ∧ ask.amount ≤ Lp.liquidity W1 held.t ∧
      0 < Lp.liquidity W1 held.t ∧ Lp.WordsApart W1 held.t ∧ Lp.hasSubscriber W1 held.t = false ∧
      (Lp.NoRequest execution.running.state.world → Lp.NoRequest W1)) ∧
    held.pool.currency1 = B.token.addr ∧
    (B.token.addr ≠ manager ∧ B.token.addr ≠ Posm.addr) ∧
    (held.pool.currency0 ≠ 0 → held.pool.currency0 ≠ manager ∧ held.pool.currency0 ≠ Posm.addr) ∧
    held.pool.currency0.toU256.toNat < held.pool.currency1.toU256.toNat ∧
    ((∃ Gh, RelOn S W1 Gh) ∧ (∀ pre ∈ (Lp.position W1 held.t).readPre, pre ∈ S) ∧
      LockFactsOn S W1 ∧ PreApart (S ++ constantPres) ∧ Locked W1 ∧
      (B.token.balance W1 manager < 2 ^ 127 →
        (held.pool.currency0 ≠ 0 → books.forCurrency0.token.balance W1 manager < 2 ^ 127) →
        ∀ i : Fin 2, Lp.owed W1 held.t ask.amount i < 2 ^ 127)) ∧
    (deltaPre Posm.addr (Lp.poolKey W1 held.t).currency0 ∈ S ∧
      deltaPre Posm.addr (Lp.poolKey W1 held.t).currency1 ∈ S ∧
      bitmapPre (Lp.poolKey W1 held.t)
        (PoolManager.flipWordPos (PoolManager.intW (Lp.position W1 held.t).lo.val)
          (PoolManager.intW (Lp.poolKey W1 held.t).tickSpacing.val)).toInt ∈ S ∧
      bitmapPre (Lp.poolKey W1 held.t)
        (PoolManager.flipWordPos (PoolManager.intW (Lp.position W1 held.t).hi.val)
          (PoolManager.intW (Lp.poolKey W1 held.t).tickSpacing.val)).toInt ∈ S) ∧
    PreApart (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr] ++
      constantPres) ∧
    (∀ a, (∀ b ∈ B.token.reads ++ B.allowanceReads,
        manager ≠ b ∧ (Lp.callbackWorld W1 a).state.Protected b) ∧
      TokenState (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr])
        B.token 0 (Lp.callbackWorld W1 a) 0 ∧
      (∀ s, B.allowance (Lp.callbackWorld W1 a) manager s = 0) ∧
      ((Lp.callbackWorld W1 a).state.get B.token.addr).code.size ≠ 0 ∧
      Lp.FirstAt held.pool.currency0 books.forCurrency0
        (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr]) 0 0
        (Lp.callbackWorld W1 a)) ∧
    ((W1.state.getCode B.token.addr).size ≠ 0 ∧
      getDelegatedCodeAddress (W1.state.getCode B.token.addr) = none) ∧
    (held.pool.currency0 ≠ 0 → (W1.state.getCode held.pool.currency0).size ≠ 0 ∧
      getDelegatedCodeAddress (W1.state.getCode held.pool.currency0) = none) := by
  intro W1 S B
  have token : held.pool.currency1 = books.forCurrency1.token.addr := by
    have side := behave .token1
    by_cases ether : held.pool.currency1 = 0
    · simp only [currencyOf, ether, ↓reduceIte] at side
      have ordered := Lp.currencies_ordered_of_read forks read side.1.1 certain.2
      rw [ether] at ordered
      exact absurd ordered (Nat.not_lt_zero _)
    · simp only [currencyOf, ether, ↓reduceIte, RuleBooks.forSide] at side
      exact side.1.symm
  have parts := Lp.positionParts_of_same read sends.1 same
  obtain ⟨-, quiet, -, hpart, holds⟩ := parts
  obtain ⟨positionKept, ownerKept, liquidityKept, unsubscribed, noRequest⟩ :=
    Lp.firstLeg_parts read certain same hrun posm leg ht subscriberKept subscriberLock
  obtain ⟨pool, rel, listed, facts, preApart, locked, ordered, owedFits, tokenAt⟩ :=
    Lp.joinBooks_at_notified forks read sends run behave certain same hrun posm hfork leg positionKept
  obtain ⟨-, ⟨inHist, nonzero, owner, -⟩, -⟩ := read
  refine Lp.legJoinPremises_of behave token (Lp.firstLeg_code hrun P managerCode_size_ne hmgr)
    (Lp.firstLeg_code hrun P Posm.code_size_ne hposm) ?_ ?_ nonzero ?_ ?_ unsubscribed noRequest
    (fun x member => List.mem_append_right _ member) pool rel listed facts preApart locked ordered owedFits tokenAt ?_
  · change Lp.NoRemovalHook (Lp.position st2.world held.t).key
    rw [positionKept]
    exact quiet
  · change Lp.owner st2.world held.t = _
    exact ownerKept.trans ((same inHist).1.trans owner)
  · change _ ≤ Lp.liquidity st2.world held.t
    rw [liquidityKept]
    exact hpart
  · change 0 < Lp.liquidity st2.world held.t
    rw [liquidityKept]
    exact holds
  · intro b size nd
    change (st2.world.state.getCode b).size ≠ 0 ∧ getDelegatedCodeAddress (st2.world.state.getCode b) = none
    rw [Lp.firstLeg_code hrun P size (Lp.call_code_of_now run size nd rfl)]
    refine ⟨size, ?_⟩
    unfold getDelegatedCodeAddress
    rw [ite_eq_right nd]

end Blanc.V4

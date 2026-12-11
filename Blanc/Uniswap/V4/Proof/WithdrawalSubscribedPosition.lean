import Blanc.Uniswap.V4.Proof.WithdrawalSubscribedBooks
import Blanc.Uniswap.V4.Proof.WithdrawalLiquidityKept
import Blanc.Uniswap.V4.Proof.IntegrityPosmStep
import Blanc.Lift.QuietCallStorage

/-!
# The position across a subscribed withdrawal's first leg

A subscribed position's withdrawal is the position manager's `multicall([unsubscribe(t), removal])`.
Its removal starts in the world `st2` the first leg left (`Lp.FirstLeg`). This module shows the
position the token names there is the one where the transaction's call started
(`Lp.positionKept_firstLeg`), the `positionKept` premise of `Lp.joinBooks_at_notified`:

* `unsubscribe(t)`'s two stores, the subscriber word `_subscriber[t]` and the record word
  `positionInfo[t]` with its low byte (the subscriber flag) cleared, leave the record above its
  flag byte and the three filed key words (`RecordKept`), so the position (`Lp.position_world2`);
  the slots are apart by the position manager's hash premise, for the position as read
  (`CertainThroughout`);
* the notification, when one was made, is among the calls the two contracts made in the
  transaction's call, with the world after it the one `unsubscribe(t)` stopped in
  (`Lp.firstLeg_notification`); across it the position is kept by `subscriberKept`;
* the bundle's frame resumes in that world and reaches its second `DELEGATECALL` without a call
  or a change of world.

The one premise about the subscriber, `subscriberKept`, asks the position kept across each call
to outside code (`¬ Lp.Ours`) among the two contracts' calls in the transaction's call: integrity
across outside calls. A notification sent to either contract keeps every storage word, so the
position (`Lp.notifyOurs_samePosition`): neither dispatches `notifyUnsubscribe`'s selector, so its
frame runs no `SSTORE` and no message operation (the position manager's fallback spine, the
manager's selector scan) and, finishing, no `SELFDESTRUCT`. It also keeps the position manager's
transient storage, so no request is in progress after it if none was before
(`Lp.notifyOurs_noRequest`): it runs no `TSTORE` in the position manager's frame (the fallback
spine runs none; the manager's `TSTORE`s write the manager's own words).
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4 Headline Proof
open PositionManager.GasUnsubscribe (NotifyMade notifyChild notify_packet world1 world2 world2_info)

/-! ### Calls listed at a list's own level -/

open Classical in
/-- **A call at a list's own level is among the two contracts' calls of what is kept of it**, for
any callees followed, with the same call and world after. -/
theorem mem_callsAmong_ownCalls_keeping (follow : CallContext → Prop) : ∀ (L : List Item)
    (made : Call) (inside : List Item) (after : World), Item.call made inside after ∈ calls L →
    ∃ inside', (⟨made, inside', after⟩ : CallMade) ∈ callsAmong (ownCalls (keeping follow L))
  | [], _, _, _, h => by cases h
  | .step b :: rest, made, inside, after, h => by
    rw [keeping, callsAmong_ownCalls_step]
    exact mem_callsAmong_ownCalls_keeping follow rest made inside after h
  | .call m i a :: rest, made, inside, after, h => by
    rw [keeping, callsAmong_ownCalls_call]
    rcases List.mem_cons.mp h with h | h
    · cases h
      exact ⟨_, List.mem_cons_self⟩
    · obtain ⟨i', mem⟩ := mem_callsAmong_ownCalls_keeping follow rest made inside after h
      exact ⟨i', List.mem_cons_of_mem _ (List.mem_append_right _ mem)⟩

/-! ### `unsubscribe(t)`'s two stores keep the position -/

/-- The record word with its flag byte cleared reads the same above it. -/
theorem flagCleared_div (x : U256) :
    (U256.and 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00 x).toNat / 2 ^ 8 =
      x.toNat / 2 ^ 8 := by
  have hx := U256.toNat_lt x
  rw [U256.toNat_and,
    show (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00 : U256).toNat =
      (2 ^ 248 - 1) * 2 ^ 8 from by decide +kernel]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases h : i + 8 < 256
  · simp only [show 8 ≤ i + 8 by omega, decide_true, Bool.true_and, show i + 8 - 8 < 248 by omega,
      Bool.true_and]
  · have hf : x.toNat.testBit (i + 8) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hf, Bool.and_false]

/-- The slot of a token-keyed mapping entry, as the bytecode hashes it. -/
theorem Posm.tokenSlot_eq (t : U256) (b : U256) :
    hashSlot (Posm.tokenPre t b.toNat) 0 = (keccakTwoWords t b).toNat := by
  unfold Posm.tokenPre wordOf
  rw [toU256_toNat]
  exact PoolManager.hashSlot_mapPre_zero t b

/-- **`unsubscribe(t)`'s two stores keep the position.** In `world2 W ctx v`, written in the
position manager's storage, the record word above its flag byte is as in `W` (the store keeps it,
read at `W` as `v.info`) and the three filed key words are as in `W` (apart from both stores), so
`Lp.position` reads the same. -/
theorem Lp.position_world2 {W : World} {ctx : CallContext} {v : PositionManager.GasUnsubscribe.Vals}
    {t : U256} (hrec : ctx.recipient = Posm.addr) (ht : v.t = t)
    (info : (Jaune.State.get W.state Posm.addr).storage.get (keccakTwoWords t 0x9) = v.info)
    (apart97 : keccakTwoWords t 0x9 ≠ keccakTwoWords t 0x7)
    (filed : ∀ j < 3, filedSlot W t j ≠ (keccakTwoWords t 0x7).toNat ∧
      filedSlot W t j ≠ (keccakTwoWords t 0x9).toNat) :
    Lp.position (world2 W ctx v) t = Lp.position W t := by
  subst ht
  refine Headline.Lp.position_eq_of_recordKept ⟨?_, fun j hj => ?_⟩
  · rw [Posm.info_eq, Posm.info_eq]
    unfold Posm.word
    rw [← hrec, world2_info W ctx v apart97, ← info, hrec]
    exact flagCleared_div _
  · have width : filedSlot W v.t j < 2 ^ 256 := Nat.mod_lt _ (Nat.two_pow_pos 256)
    have ne (k : U256) (h : filedSlot W v.t j ≠ k.toNat) : (filedSlot W v.t j).toU256 ≠ k := by
      intro e
      apply h
      rw [← e, U256.toNat_toU256_of_lt width]
    obtain ⟨ne7, ne9⟩ := filed j hj
    unfold sload world2 world1 sstoreWorld
    dsimp only
    rw [hrec, State.setStorageValue_get_self, Storage.get_set_ne _ (ne _ ne7).symm,
      State.setStorageValue_get_self, Storage.get_set_ne _ (ne _ ne9).symm]

/-- **The position manager's slots for the position are apart**, from its hash premise for the
position as read at `wr`, at a world `W` whose record agrees with `wr`'s above the flag byte: the
record word and the subscriber word differ, and neither is a filed key word. -/
theorem Lp.unsubscribeSlots_apart {hist : History} {wr W : World} {t : U256} {a : Address}
    {run : List Item} (apart : PosmSlotsApart hist wr t a run)
    (record : Posm.info W t / 2 ^ 8 = Posm.info wr t / 2 ^ 8) :
    keccakTwoWords t 0x9 ≠ keccakTwoWords t 0x7 ∧
      ∀ j < 3, filedSlot W t j ≠ (keccakTwoWords t 0x7).toNat ∧
        filedSlot W t j ≠ (keccakTwoWords t 0x9).toNat := by
  have sep := (hashSlotsApart_of_spacing (tracked := Posm.listedPre wr t a) apart.1 apart.2
    (fun x m => List.mem_append_right _ (List.mem_append_left _ m))).1
  have m7 : Posm.tokenPre t 7 ∈ Posm.listedPre wr t a := by
    simp only [Posm.listedPre, Posm.subscriberBase, List.mem_cons, true_or, or_true]
  have m9 : Posm.tokenPre t 9 ∈ Posm.listedPre wr t a := by
    simp only [Posm.listedPre, Posm.infoBase, List.mem_cons, true_or, or_true]
  have mk : Posm.poolKeyPre wr t ∈ Posm.listedPre wr t a := by
    simp only [Posm.listedPre, List.mem_cons, List.not_mem_nil, true_or, or_true]
  have s7 : hashSlot (Posm.tokenPre t 7) 0 = (keccakTwoWords t 0x7).toNat :=
    Posm.tokenSlot_eq t 7
  have s9 : hashSlot (Posm.tokenPre t 9) 0 = (keccakTwoWords t 0x9).toNat :=
    Posm.tokenSlot_eq t 9
  have off0 : (0 : Nat) ∈ slotOffsets := by decide
  have tok79 : Posm.tokenPre t 9 ≠ Posm.tokenPre t 7 := by
    rw [Posm.tokenPre_eq, Posm.tokenPre_eq]
    intro e
    exact absurd (List.append_cancel_left e) (by decide +kernel)
  have keyTok (b : Nat) (hb : b < 2 ^ 256) (ne : b ≠ 10) :
      Posm.poolKeyPre wr t ≠ Posm.tokenPre t b := by
    unfold Posm.poolKeyPre Posm.tokenPre mapPre Posm.poolKeysBase
    intro e
    have len : (wordOf (bits (Posm.info wr t) 56 200 * 2 ^ 56)).length = (wordOf t.toNat).length := by
      unfold wordOf
      rw [U256.length_toBytes, U256.length_toBytes]
    have tail := (List.append_inj e len).2
    unfold wordOf at tail
    have := congrArg (fun l => (Bytes.toU256 l).toNat) tail
    simp only [U256.toU256_toBytes] at this
    rw [U256.toNat_toU256_of_lt (by decide : (10 : Nat) < 2 ^ 256), U256.toNat_toU256_of_lt hb] at this
    exact ne this.symm
  have preEq : Posm.poolKeyPre W t = Posm.poolKeyPre wr t := by
    unfold Posm.poolKeyPre bits
    rw [show (56 : Nat) = 8 + 48 from rfl, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, record]
  refine ⟨fun e => tok79 (sep _ m9 _ m7 0 off0 0 off0 (by rw [s9, s7, e])).1, fun j hj => ?_⟩
  have offj : j ∈ slotOffsets := by
    unfold slotOffsets
    exact List.mem_append_left _ (List.mem_range.mpr (by omega))
  unfold filedSlot
  rw [preEq]
  refine ⟨fun e => keyTok 7 (by decide) (by decide) (sep _ mk _ m7 j offj 0 off0 (by rw [s7, e])).1,
    fun e => keyTok 9 (by decide) (by decide) (sep _ mk _ m9 j offj 0 off0 (by rw [s9, e])).1⟩

/-! ### The notification among the transaction's calls -/

open Classical in
/-- **The first leg's notification is among the two contracts' calls in the transaction's call**:
a call listed at `unsubscribe(t)`'s own level, in the actual prefix `P` of the bundle's frame
(`Lp.FirstLeg`), is among `callsAmong (ownCalls [attempt execution])` with the same call and world
after. -/
theorem Lp.firstLeg_call_attempt {execution : TopLevel.Execution} {s st2 : Frame.State}
    (hrun : execution.running = ⟨0, execution.frame.message.context, s⟩)
    (ours : Lp.Ours execution.frame.message.context)
    {P : Frame.Run.Prefix ⟨0, execution.frame.message.context, s⟩
      ⟨0x1be1, execution.frame.message.context, st2⟩}
    {st1 : Frame.State} {p1 : Frame.Run.Prefix ⟨0, execution.frame.message.context, s⟩
      ⟨0x1be1, execution.frame.message.context, st1⟩} {f1 : Frame} {pend1 : Pending} {pc1 : Nat}
    {cr1 : Frame.Running} {out1 rs1 : Frame.State}
    {spawn1 : step ⟨0x1be1, execution.frame.message.context, st1⟩ = .ok (.spawn f1 pend1 pc1)}
    {ent1 : enter f1 = .run cr1} {run1 : Frame.Run cr1 (.exit (.ok (.finished [] out1)))}
    {hr1 : resumeCaller execution.frame.message.context.block.rules f1 pend1
      (.ok (.finished [] out1) >>= settle f1) = .ok rs1}
    {p12 : Frame.Run.Prefix ⟨pc1, execution.frame.message.context, rs1⟩
      ⟨0x1be1, execution.frame.message.context, st2⟩}
    (hP : P = Frame.Run.append p1 (.callRan spawn1 ent1 run1 hr1 p12))
    (unsubOurs : Lp.Ours f1.message.context)
    {made : Call} {inside : List Item} {after : World}
    (listed : Item.call made inside after ∈ calls (tried run1)) :
    ∃ c ∈ callsAmong (ownCalls [attempt execution]), c.call = made ∧ c.after = after := by
  obtain ⟨frame, running, ent⟩ := execution
  dsimp only at hrun ours hP spawn1 hr1 ⊢
  subst hrun
  let ex : TopLevel.Execution := ⟨frame, ⟨0, frame.message.context, s⟩, ent⟩
  have hm : Frame.run ⟨0x1be1, frame.message.context, st2⟩ = ex.outcome :=
    (Frame.Run.run_eq_of_prefix P).symm.trans ((Frame.run_iff _ _).mp ⟨ex.run⟩)
  obtain ⟨u⟩ : Nonempty (Frame.Run ⟨0x1be1, frame.message.context, st2⟩ (.exit ex.outcome)) :=
    (Frame.run_iff _ _).mpr hm
  have triedEq : tried ex.run = tried P ++ tried u := by
    rw [Subsingleton.elim ex.run (Frame.Run.append P u), CallView.tried_append]
  obtain ⟨inside', mem⟩ := mem_callsAmong_ownCalls_keeping Lp.Ours (tried run1) made inside after
    listed
  refine ⟨⟨made, inside', after⟩, ?_, rfl, rfl⟩
  change _ ∈ callsAmong (ownCalls [Item.call (ownCall ex).made.call
    (keeping Lp.Ours (tried ex.run)) (ownCall ex).made.after])
  rw [callsAmong_ownCalls_call,
    ite_eq_left (show Lp.Ours (ownCall ex).made.call.message.context from ours), triedEq, hP,
    CallView.tried_append, CallView.tried, keeping_append, keeping_append,
    keeping, keeping, ite_eq_left unsubOurs, ownCalls_append', ownCalls_append']
  have ca (l r : List Item) : callsAmong (l ++ r) = callsAmong l ++ callsAmong r :=
    List.filterMap_append
  refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
  rw [ca, ca]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  rw [callsAmong_ownCalls_step, callsAmong_ownCalls_call,
    ite_eq_left (show Lp.Ours f1.message.context from unsubOurs)]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ mem)

/-! ### A notification sent to either contract keeps the position -/

/-- **A notification sent to either contract keeps every storage word, so the position.** The
notification `unsubscribe(t)` makes (`NotifyMade`), when its callee runs the position manager or the
manager (`Lp.Ours`), is a value-free `CALL` whose frame, entered at pc `0` with
`notifyUnsubscribe(t)`'s call data, runs no `SSTORE` and no message operation (the position
manager's fallback spine, `PositionManager.FallbackDispatch.fallback_spine`; the manager's selector scan,
`PoolManager.notifyUnsubscribe_quiet`) and, finishing, no `SELFDESTRUCT`
(`posm_code_noSelfdestruct`, `PoolManager.managerCode_noDelegateOrDestruct`). So the world after it,
as `tried_call_after` describes it, holds every storage word of the world it started in
(`callItemOf_wordsKept`), and the position is the same there. -/
theorem Lp.notifyOurs_samePosition {ctx : CallContext} {v : PositionManager.GasUnsubscribe.Vals}
    {made : Call} {inside : List Item} {after : World} (t : U256) (n : NotifyMade ctx v made inside)
    (ours : Lp.Ours made.message.context)
    (ended : WordsKept made.start after ∨ ∃ out gas meter sub trail,
      made.result = .ok (.success out gas meter after sub trail)) :
    SamePosition t made.start after := by
  obtain ⟨s, m1, grant, access, -, msg, item⟩ := n
  -- The notification's frame: pc `0`, an empty stack, the notification's call data and the
  -- callee's code.
  have entered : ∀ {cr : Frame.Running}, enter (notifyChild ctx s v m1 grant access) = .run cr →
      cr.pc = 0 ∧ cr.state.machine.stack = [] ∧ cr.context.code = made.message.context.code ∧
        Bytes.toU256 (cr.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
          Nat.toU256 0xaf45dd14 := by
    intro cr he
    obtain ⟨pc0, ctx0, mach⟩ := Frame.enterWith_run he
    refine ⟨pc0, by rw [mach]; rfl, by rw [ctx0, msg], ?_⟩
    have word := PoolManager.calldataWord_shr_of_selector (PositionManager.GasUnsubscribe.notify_selector v.t)
      (by decide)
    rw [← notify_packet m1 v] at word
    rw [ctx0]
    exact word
  have quiet : ∀ {cr : Frame.Running} {raw : Except Fault Frame.Exit} (c : Frame.Run cr (.exit raw)),
      enter (notifyChild ctx s v m1 grant access) = .run cr → ∀ x ∈ Frame.Run.spine c, QuietNode x := by
    intro cr raw c he x hx
    obtain ⟨pc0, hst, hcode, word⟩ := entered he
    let F : Frame.Run.Node := ⟨cr, raw, c⟩
    rcases ours with ⟨-, mgr⟩ | ⟨-, posm⟩
    · have q := PoolManager.notifyUnsubscribe_quiet (F := F)
        (hcode.trans (mgr.trans PoolManager.code_eq_managerCode.symm)) pc0 hst
        (word.trans (by decide +kernel)) x hx
      rw [← (spine_context_of_mem (y := F) hx ▸ hcode.trans
        (mgr.trans PoolManager.code_eq_managerCode.symm) : x.start.context.code = PoolManager.code)] at q
      unfold PoolManager.quietAt at q
      refine ⟨fun op h => ?_, fun h => ?_⟩ <;> rw [h] at q <;> cases q
    · have q := PositionManager.FallbackDispatch.fallback_spine (F := F) (sel := 0xaf45dd14) (by decide +kernel)
        (by decide) (hcode.trans posm) pc0 hst word hx
      unfold PositionManager.ViewSites.quiet at q
      refine ⟨fun op h => ?_, fun h => ?_⟩ <;> rw [h] at q <;> cases q
  have noDestruct : ∀ {cr : Frame.Running} {bytes : Bytes} {s' : Frame.State}
      (c : Frame.Run cr (.exit (.ok (.finished bytes s')))),
      enter (notifyChild ctx s v m1 grant access) = .run cr →
      ∀ x ∈ Frame.Run.spine c, x.start.context.code.getOp x.start.pc ≠ some (.halt .selfdestruct) := by
    intro cr bytes s' c he x hx
    obtain ⟨pc0, -, hcode, -⟩ := entered he
    rcases ours with ⟨-, mgr⟩ | ⟨-, posm⟩
    · exact (PoolManager.managerCode_noDelegateOrDestruct (F := ⟨cr, _, c⟩) (hcode.trans mgr) pc0 rfl
        trivial x hx).1
    · exact frame_spine_not_selfdestruct PositionManager.CallSites.code_startClosed Proof.posm_code_noSelfdestruct
        (F := ⟨cr, _, c⟩) (hcode.trans posm) pc0 x hx
  have words := callItemOf_wordsKept item rfl rfl quiet noDestruct ended
  have same : Proof.SameBooks made.start after :=
    ⟨fun k => by unfold sload; rw [words], fun k => by unfold sload; rw [words]⟩
  exact same.samePosition (samePosition_refl t made.start)

/-- **A notification sent to either contract leaves the position manager's transient storage, so
no request is in progress after it if none was before.** The notification `unsubscribe(t)` makes
(`NotifyMade`), when its callee runs the position manager or the manager (`Lp.Ours`), is a
value-free `CALL` whose frame, entered at pc `0` with `notifyUnsubscribe(t)`'s call data, runs no
message operation and no `TSTORE` in the position manager's frame (the position manager's fallback
spine runs none, `PositionManager.FallbackDispatch.fallback_spine`; the manager's selector scan,
`PoolManager.notifyUnsubscribe_quiet`, runs no message operation, and its `TSTORE`s write the
manager's own words) and, finishing, no `SELFDESTRUCT`. So the world after it, as `tried_call_ends`
describes it, holds the position manager's transient storage of the world it started in
(`callItemOf_transientKept`). -/
theorem Lp.notifyOurs_noRequest {ctx : CallContext} {v : PositionManager.GasUnsubscribe.Vals}
    {made : Call} {inside : List Item} {after : World} (n : NotifyMade ctx v made inside)
    (ours : Lp.Ours made.message.context)
    (ended : made.start = after ∨ ∃ out gas meter sub trail,
      made.result = .ok (.success out gas meter after sub trail)) :
    Lp.NoRequest made.start → Lp.NoRequest after := by
  obtain ⟨s, m1, grant, access, -, msg, item⟩ := n
  -- The notification's frame: pc `0`, an empty stack, the notification's context and call data.
  have entered : ∀ {cr : Frame.Running}, enter (notifyChild ctx s v m1 grant access) = .run cr →
      cr.pc = 0 ∧ cr.state.machine.stack = [] ∧ cr.context = made.message.context ∧
        Bytes.toU256 (cr.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
          Nat.toU256 0xaf45dd14 := by
    intro cr he
    obtain ⟨pc0, ctx0, mach⟩ := Frame.enterWith_run he
    refine ⟨pc0, by rw [mach]; rfl, by rw [ctx0, msg], ?_⟩
    have word := PoolManager.calldataWord_shr_of_selector (PositionManager.GasUnsubscribe.notify_selector v.t)
      (by decide)
    rw [← notify_packet m1 v] at word
    rw [ctx0]
    exact word
  have quiet : ∀ {cr : Frame.Running} {raw : Except Fault Frame.Exit} (c : Frame.Run cr (.exit raw)),
      enter (notifyChild ctx s v m1 grant access) = .run cr →
      ∀ x ∈ Frame.Run.spine c, TransientQuietNode Posm.addr x := by
    intro cr raw c he x hx
    obtain ⟨pc0, hst, hctx, word⟩ := entered he
    let F : Frame.Run.Node := ⟨cr, raw, c⟩
    have xctx : x.start.context = made.message.context :=
      (spine_context_of_mem (y := F) hx).trans hctx
    rcases ours with ⟨mgrRec, mgr⟩ | ⟨-, posm⟩
    · have q := PoolManager.notifyUnsubscribe_quiet (F := F)
        ((congrArg CallContext.code hctx).trans (mgr.trans PoolManager.code_eq_managerCode.symm)) pc0 hst
        (word.trans (by decide +kernel)) x hx
      rw [← ((congrArg CallContext.code xctx).trans
        (mgr.trans PoolManager.code_eq_managerCode.symm) : x.start.context.code = PoolManager.code)] at q
      unfold PoolManager.quietAt at q
      refine ⟨fun op h => ?_, fun _ => ?_⟩
      · rw [h] at q
        cases q
      · rw [xctx, mgrRec]
        decide +kernel
    · have q := PositionManager.FallbackDispatch.fallback_spine (F := F) (sel := 0xaf45dd14) (by decide +kernel)
        (by decide) ((congrArg CallContext.code hctx).trans posm) pc0 hst word hx
      unfold PositionManager.ViewSites.quiet at q
      refine ⟨fun op h => ?_, fun h => ?_⟩ <;> rw [h] at q <;> cases q
  have noDestruct : ∀ {cr : Frame.Running} {bytes : Bytes} {s' : Frame.State}
      (c : Frame.Run cr (.exit (.ok (.finished bytes s')))),
      enter (notifyChild ctx s v m1 grant access) = .run cr →
      ∀ x ∈ Frame.Run.spine c, x.start.context.code.getOp x.start.pc ≠ some (.halt .selfdestruct) := by
    intro cr bytes s' c he x hx
    obtain ⟨pc0, -, hctx, -⟩ := entered he
    rcases ours with ⟨-, mgr⟩ | ⟨-, posm⟩
    · exact (PoolManager.managerCode_noDelegateOrDestruct (F := ⟨cr, _, c⟩)
        ((congrArg CallContext.code hctx).trans mgr) pc0 rfl trivial x hx).1
    · exact frame_spine_not_selfdestruct PositionManager.CallSites.code_startClosed Proof.posm_code_noSelfdestruct
        (F := ⟨cr, _, c⟩) ((congrArg CallContext.code hctx).trans posm) pc0 x hx
  have kept := callItemOf_transientKept Posm.addr item rfl rfl quiet noDestruct ended
  intro none
  unfold Lp.NoRequest tload at none ⊢
  rw [kept]
  exact none

/-! ### The position kept across the first leg -/

/-- **The position kept across a subscribed bundle's first leg.** Where the bundle's frame reaches
its second `DELEGATECALL`, in the world `st2` the actual prefix `P` leaves (`Lp.FirstLeg`, for the
token's values `v`, `v.t = held.t`), the position the token names is the one where the
transaction's call started: from the headline's `read`, `certain` and integrity's `same`, with the
call the bundle's frame of the position manager, and `subscriberKept`: across each call the two
contracts made in the call that sends `notifyUnsubscribe(held.t)` from the position manager, the
position is kept.

* `unsubscribe(t)`'s stores keep the position from the call's start to `world2`
  (`Lp.position_world2`, slots apart by `Lp.unsubscribeSlots_apart`);
* `unsubscribe(t)` stops in `world2`, or in the world after its notification, which started in
  `world2` and is among the transaction's calls (`Lp.firstLeg_call_attempt`): `subscriberKept`;
* the bundle's frame resumes in that world and reaches `st2` in it. -/
theorem Lp.positionKept_firstLeg {hist : History} {freshAt posmFreshAt readAt : Nat}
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
      ¬ Lp.Ours c.call.message.context → SamePosition held.t c.call.start c.after) :
    Lp.position st2.world held.t = Lp.position execution.running.state.world held.t := by
  obtain ⟨st1, p1, f1, pend1, pc1, cr1, out1, rs1, spawn1, ent1, run1, hr1, p12, hP, -, -,
    -, -, -, rec1, code1, -, rsWorld, -, info1, st2rs, kept1⟩ := leg
  obtain ⟨-, ⟨inHist, -⟩, -, -⟩ := read
  have startW : execution.running.state.world = s.world := by rw [hrun]
  have samePos := same inHist
  rw [startW] at samePos ⊢
  obtain ⟨apart97, filed⟩ := Lp.unsubscribeSlots_apart (certain.2 inHist).2 samePos.2.2.2.2.2.2
  have toWorld2 : Lp.position (world2 s.world f1.message.context v) held.t =
      Lp.position s.world held.t :=
    Lp.position_world2 rec1 ht (by rw [← ht]; exact info1) apart97 filed
  rw [st2rs, rsWorld]
  rcases kept1 with atWorld2 | ⟨made, inside, listed, notify, start⟩
  · rw [atWorld2]
    exact toWorld2
  · obtain ⟨c, mem, hcall, hafter⟩ := Lp.firstLeg_call_attempt hrun (.inr posm) hP
      (.inr ⟨rec1, code1⟩) listed
    have kept : SamePosition held.t c.call.start c.after := by
      by_cases ours : Lp.Ours c.call.message.context
      · rw [hcall] at ours ⊢
        rw [hafter]
        obtain ⟨s', m1, grant, access, -, msg, -⟩ := id notify
        exact Lp.notifyOurs_samePosition held.t notify ours
          (tried_call_after run1 listed (by rw [msg]; rfl) (by rw [msg]; rfl))
      · exact subscriberKept c mem ours
    rw [← hafter, kept.2.1, hcall, start]
    exact toWorld2

end Blanc.V4

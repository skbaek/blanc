import Blanc.Lift.UniswapV4.PoolManager.ClearSpine
import Blanc.Uniswap.V4.Proof.SegmentClear
import Blanc.Lift.UniswapV4.PoolManager.DispatchCoverage
import Blanc.Uniswap.V4.Proof.SegmentStart

/-! The deployed clear selector satisfies the accounting law on the actual checked segment. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

theorem clear_selector_eq : selector "clear(address,uint256)" = 0x80f0b44c := by
  decide +kernel

private theorem clear_selector_route :
    (findSelector (Nat.toU256 0x80f0b44c) 32 c0_dispatch_head).map Subtype.val = some 225 := by
  decide +kernel

private theorem clear_selector_body : cert.prog[225]? = some t_0d87_c225 := rfl

private theorem clear_read_selector {F : Frame.Run.Node}
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> 224 = Nat.toU256 0x80f0b44c) :
    Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Nat.toU256 0x80f0b44c :=
  selector

/-- The actual dispatcher and body show that no segment can start at or resume from a call,
and that every finishing node is a STOP preceded by the caller's delta hash. -/
theorem clear_frame_spine {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true)
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> 224 = Nat.toU256 0x80f0b44c) :
    SpineHist (clearNodeOb (deltaPre F.start.context.caller (clearCurrency F.start.context))) [] F := by
  have hsel := clear_read_selector selector
  obtain ⟨out, st, raw⟩ := rawFinished_form finished
  rcases F with ⟨r, exit, t⟩
  dsimp only at raw
  subst exit
  have hcode := frame.code.trans code_eq_managerCode.symm
  obtain ⟨tree, htree, hsp⟩ := lift_sound_spine cert_check (cert_law _) hcode frame.entered.pc (by trivial) t
  have entry : cert.prog[0]? = some t_0000_c0 := rfl
  rw [entry] at htree
  obtain ⟨rfl⟩ := Option.some.inj htree
  have mem : r.state.memory.ByteEq Memory.empty := by
    have empty : r.state.memory = Memory.empty := frame.entered.memory
    rw [empty]
    exact Memory.ByteEq.refl _
  apply SpineSegH.spineHist (manager_dispatch_spine hsel (by decide) clear_selector_route
    hsp rfl frame.entered.stack mem _)
  intro nx g found hs hc hst hm
  rw [clear_selector_body] at found
  obtain ⟨rfl⟩ := Option.some.inj found
  exact c225_clear_spine hs hc hst hm

private theorem clear_stop_state {m : Frame.Run.Node} {out : Bytes} {st : Frame.State}
    (hop : m.start.getOp = some (.halt .stop)) (hex : m.exit = .ok (.finished out st)) :
    st = m.start.state := by
  rcases m with ⟨r, exit, run⟩
  dsimp only at hex hop
  subst exit
  have h := (run_of_halt run (step_of_halt (l := .stop) hop)).1
  simp only [HaltOp.step, Except.ok.injEq, Frame.Exit.finished.injEq] at h
  exact h.2.symm

private theorem clear_count_word {before after amount : U256}
    (eq : after = if amount = 0 then before else before + U256.max) :
    ((after.toNat : Int) - (before.toNat : Int)) % 2 ^ 256 =
      (-(if amount.toNat = 0 then 0 else 1) : Int) % 2 ^ 256 := by
  by_cases h : amount = 0
  · rw [h, ite_eq_left rfl] at eq
    rw [h, eq, U256.toNat_zero, ite_eq_left rfl, Int.sub_self, Int.neg_zero]
  · have hn : amount.toNat ≠ 0 := fun hn => h (U256.toNat_inj _ _ (hn.trans U256.toNat_zero.symm))
    rw [ite_eq_right h] at eq
    rw [eq, ite_eq_right hn, U256.toNat_add, Nat.lowBits,
      show U256.max.toNat = 2 ^ 256 - 1 by decide]
    have bound := U256.toNat_lt before
    omega

private theorem clear_body_world {ctx : CallContext} {w w' : World}
    (recipient : ctx.recipient = manager) (effect : ClearBodyEffect ctx w w') :
    ClearWorldEffect ctx.caller (clearCurrency ctx) w w' := by
  obtain ⟨amount, fits, old, final⟩ := effect.amount
  have changeKey := clearDeltaSlot_eq ctx
  rw [recipient, changeKey] at old
  refine ⟨(v4_unlocked_eq_tload w).mpr (by rw [← recipient]; exact effect.unlocked),
    fun k => by unfold sload; rw [final.persistent], ?_, ?_, ?_, ?_⟩
  · unfold tload
    rw [old]
    exact fits
  · have h := final.value
    rw [recipient, changeKey] at h
    unfold tload
    rw [h, U256.toNat_zero]
  · have h := final.count
    rw [recipient, countSlotU256_eq] at h
    unfold deltaCount tload
    rw [old]
    exact clear_count_word h
  · intro k hk other notCount
    have deltaKey : k.toU256 ≠ clearDeltaSlot ctx := by
      intro h
      rw [changeKey] at h
      have e := congrArg U256.toNat h
      rw [U256.toNat_toU256_of_lt hk, U256.toNat_toU256_of_lt (hashSlot_lt _ _)] at e
      exact other e
    have countKey : k.toU256 ≠ countSlotU256 := by
      intro h
      rw [countSlotU256_eq] at h
      have e := congrArg U256.toNat h
      rw [U256.toNat_toU256_of_lt hk, U256.toNat_toU256_of_lt
        (by unfold countSlot stringSlot; exact Nat.mod_lt _ (by decide))] at e
      exact notCount e
    have h := final.other k.toU256 deltaKey countKey
    rw [recipient] at h
    exact congrArg U256.toNat h

private theorem clear_outcome {F : Frame.Run.Node} {out : Bytes} {st : Frame.State}
    (frame : ManagerFrame F) (raw : F.exit = .ok (.finished out st))
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> 224 = Nat.toU256 0x80f0b44c)
    (length : 4 ≤ F.start.context.calldata.length ∧ F.start.context.calldata.length < 2 ^ 128)
    (offCount : clearDeltaSlot F.start.context ≠ countSlotU256) :
    ClearWorldEffect F.start.context.caller (clearCurrency F.start.context) (nodeWorldN F) st.world := by
  have hsel := clear_read_selector selector
  rcases F with ⟨r, exit, t⟩
  dsimp only at raw
  subst exit
  have hcode := frame.code.trans code_eq_managerCode.symm
  obtain ⟨tree, htree, hrun⟩ := lift hcode frame.entered.pc (by trivial) t
  have entry : cert.prog[0]? = some t_0000_c0 := rfl
  rw [entry] at htree
  obtain ⟨rfl⟩ := Option.some.inj htree
  have mem : r.state.memory.ByteEq Memory.empty := by
    have empty : r.state.memory = Memory.empty := frame.entered.memory
    rw [empty]
    exact Memory.ByteEq.refl _
  obtain ⟨s, g, found, hs, hst, hm, hw⟩ := manager_dispatch_entry length hsel (by decide)
    clear_selector_route hrun frame.entered.stack mem rfl
  rw [clear_selector_body] at found
  obtain ⟨rfl⟩ := Option.some.inj found
  exact clear_body_world (beq_iff_eq.mp frame.runsAs) (c225_clear_spec offCount hs hst hm hw).2

private theorem clear_spine_final {m : Frame.Run.Node} (h : IsFinishNode m = true) :
    m.parentNext = none := by
  rcases m with ⟨r, out, run⟩
  cases run <;> first | rfl | cases h

private theorem clear_no_spawn {m : Frame.Run.Node} (h : IsCallNode m = false) :
    nodeSpawn m = none := by
  unfold nodeSpawn spawnOf bare
  unfold IsCallNode at h
  cases hh : m.head <;> first | rfl | (rw [hh] at h; cases h)

/-- The observed segment of a successful clear call only changes transient accounting. -/
theorem clearSegment_words {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node} {S : List Bytes}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (size : FrameSized F)
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> 224 = Nat.toU256 0x80f0b44c)
    (start : SegStartDone F prev n) (finish : SegEndN n m)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    : prev = none ∧ n = F ∧ nodeSpawn m = none ∧
      deltaPre F.start.context.caller (clearCurrency F.start.context) ∈ S ++ segPreN n m ∧
      ClearWorldEffect F.start.context.caller (clearCurrency F.start.context) (nodeWorldN n) (nodeWorldN m) := by
  have hist := clear_frame_spine frame finished selector
  have noCall (w : Frame.Run.Node) (hw : w ∈ Frame.Run.spine F.run) : IsCallNode w = false := by
    obtain ⟨_, _, h⟩ := hist.mem hw
    cases c : IsCallNode w
    · rfl
    · exact (h.2.2.1 c).elim
  have entry : prev = none ∧ n = F := segStartDone_of_no_call noCall start
  obtain ⟨hp, hn⟩ := entry
  subst prev
  subst n
  have no := noCall m finish.1
  have hfin := finish.2.1
  rw [no, Bool.false_or] at hfin
  obtain ⟨j, hj, observed⟩ := hist.mem finish.1
  obtain ⟨hashed, hop⟩ := observed.2.2.2 hfin
  have written : deltaPre F.start.context.caller (clearCurrency F.start.context) ∈ S ++ segPreN F m := by
    apply List.mem_append_right
    unfold segPreN segNodes
    rw [spine_of_parentNext_none (clear_spine_final hfin), List.length_singleton,
      Nat.sub_add_cancel (Nat.one_le_of_lt (List.getElem?_eq_some_iff.mp hj).1), List.take_length]
    rw [List.nil_append] at hashed
    obtain ⟨x, hx, hxhash⟩ := List.mem_filterMap.mp hashed
    exact List.mem_filterMap.mpr ⟨x, List.mem_of_mem_take hx, hxhash⟩
  have offCount : clearDeltaSlot F.start.context ≠ countSlotU256 := by
    intro he
    rw [clearDeltaSlot_eq, countSlotU256_eq] at he
    have e := congrArg U256.toNat he
    rw [U256.toNat_toU256_of_lt (hashSlot_lt _ _), U256.toNat_toU256_of_lt
      (by unfold countSlot stringSlot; exact Nat.mod_lt _ (by decide))] at e
    exact clear_delta_ne_const apart written
      (List.mem_map_of_mem (by decide : "NonzeroDeltaCount" ∈ ["Unlocked", "NonzeroDeltaCount", "Currency", "ReservesOf"])) e
  obtain ⟨out, st, raw⟩ := rawFinished_form finished
  obtain ⟨_, same, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F m).mpr finish.1
  have hstop := clear_stop_state hop (same.trans raw)
  have enough := (manager_frame_dispatch frame finished size).1
  have effect := clear_outcome frame raw selector ⟨enough, size.1⟩ offCount
  rw [hstop] at effect
  exact ⟨rfl, rfl, clear_no_spawn no, written, effect⟩

/-- Accounting for the deployed clear selector at the actual F4 segment boundary.
The kept finished frame's calldata contains the selector, and its hash-separated segment
clears only the caller's nonnegative delta and its count. -/
theorem segment_clear {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node} {S : List Bytes} {G : Ghost}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (size : FrameSized F)
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> 224 = Nat.toU256 0x80f0b44c)
    (start : SegStartDone F prev n) (finish : SegEndN n m)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n)) (rel : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' := by
  obtain ⟨rfl, rfl, noSpawn, written, effect⟩ := clearSegment_words frame finished size selector start finish apart
  exact effect.segment noSpawn apart written fresh parse rel

/-- The clear selector in the deployed manager's accounting case split. -/
theorem segmentRulesAt_clear {F : Frame.Run.Node}
    (selector : managerSelectorWord F.start.context = Nat.toU256 0x80f0b44c) :
    SegmentRulesAt F := by
  intro S prev n m G frame finished _ size start finish _ _ _ _ _ _ apart fresh parse rel
  exact segment_clear frame finished size selector start finish apart fresh parse rel

end Blanc.V4.Proof

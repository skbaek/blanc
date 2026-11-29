import Blanc.Uniswap.V4.Proof.SolvencyStepOther
import Blanc.Uniswap.V4.Proof.SegmentSync
import Blanc.Uniswap.V4.Proof.SegmentConfig
import Blanc.Lift.UniswapV4.PoolManager.SyncSpine

/-! Accounting at the concrete boundaries of the deployed sync selector. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

theorem sync_key_ne {k j : Nat} (hk : k < 2^256) (hj : j < 2^256) (ne : k ≠ j) : k.toU256 ≠ j.toU256 := by
  intro same
  apply ne
  have vals := congrArg U256.toNat same
  rwa [U256.toNat_toU256_of_lt hk, U256.toNat_toU256_of_lt hj] at vals

/-- A terminal opcode has neither a parent successor nor a spawned call. -/
theorem terminal_node_facts {stop : Frame.Run.Node} {op : HaltOp} (run : SFunc.RunSpine cert stop (.last op) none) :
    stop.parentNext = none ∧ IsCallNode stop = false ∧ nodeSpawn stop = none := by
  cases run with
  | last hop _ next _ =>
    have no : IsCallNode stop = false := by
      cases call : IsCallNode stop
      · rfl
      · obtain ⟨op, found⟩ := isCallNode_getOp call
        rw [hop] at found
        cases found
    refine ⟨next, no, ?_⟩
    cases spawn : nodeSpawn stop with
    | none => rfl
    | some s =>
      have flag := isCallNode_of_spawn (v := bare stop) spawn
      change IsCallNode stop = true at flag
      rw [no] at flag
      cases flag

theorem sync_stop_facts {stop : Frame.Run.Node} (run : SFunc.RunSpine cert stop (.last .stop) none) :
    stop.parentNext = none ∧ IsCallNode stop = false ∧ nodeSpawn stop = none :=
  terminal_node_facts run

/-- A terminal opcode following a quiet prefix is the only boundary of the frame. -/
theorem quiet_terminal_segment {F stop n m : Frame.Run.Node} {prev : Option Frame.Run.Node} {op : HaltOp}
    (run : SFunc.RunSpine cert stop (.last op) none) (quiet : QuietPrefix F stop)
    (start : SegStartDone F prev n) (finish : SegEndN n m) :
    prev = none ∧ n = F ∧ m = stop ∧ nodeSpawn stop = none := by
  obtain ⟨next, no, spawn⟩ := terminal_node_facts run
  have all (x : Frame.Run.Node) (hx : x ∈ Frame.Run.spine F.run) : IsCallNode x = false := by
    cases h : IsCallNode x
    · rfl
    · have here := quiet.boundary hx (show (IsCallNode x || IsFinishNode x) = true by rw [h, Bool.true_or])
      rw [spine_of_parentNext_none next, List.mem_singleton] at here
      rw [here, no] at h
      cases h
  obtain ⟨p, eq⟩ := segStartDone_of_no_call all start
  subst n
  have last := quiet.boundary finish.1 finish.2.1
  rw [spine_of_parentNext_none next, List.mem_singleton] at last
  exact ⟨p, rfl, last, spawn⟩

theorem sync_stop_segment {F stop n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (run : SFunc.RunSpine cert stop (.last .stop) none) (quiet : QuietPrefix F stop)
    (start : SegStartDone F prev n) (finish : SegEndN n m) :
    prev = none ∧ n = F ∧ m = stop ∧ nodeSpawn stop = none :=
  quiet_terminal_segment run quiet start finish

theorem sync_native_segment {F stop : Frame.Run.Node}
    (run : SFunc.RunSpine cert stop (.last .stop) none) (quiet : QuietPrefix F stop)
    (store : SyncStore manager syncedCurrencySlotU256 0 F.start.state.world stop.start.state.world) : SegmentRulesAt F := by
  intro S prev n m G _ _ _ _ start finish _ _ _ _ _ _ apart fresh parse rel
  obtain ⟨rfl, same, last, no⟩ := sync_stop_segment run quiet start finish
  subst n
  subst m
  have words : SyncWords (nodeWorldN F) (nodeWorldN stop) := by
    refine ⟨fun k => congrArg (fun s : State => ((s.get manager).storage.get k.toU256).toNat) store.state, ?_⟩
    intro k hk other _
    have ne := sync_key_ne hk (hashSlot_lt _ _) other
    change k.toU256 ≠ syncedCurrencySlot.toU256 at ne
    rw [← syncedCurrencySlotU256_eq] at ne
    exact congrArg U256.toNat (store.other k.toU256 ne)
  have cleared : syncedCurrency (nodeWorldN stop) = 0 := by
    rw [v4_syncedCurrency_eq_tload]
    change ((stop.start.state.world.transientStorage.getD manager .empty).get syncedCurrencySlotU256).toAddress = 0
    rw [store.read]
    rfl
  refine words.segment apart fresh parse rel no (fun _ => rfl) ?_ ?_
  · intro c
    unfold creditStatic
    simp only [startSpawnN, Option.bind_none, and_true, and_self, ite_self, add_zero]
    split
    · exact Nat.cast_nonneg _
    · exact le_refl _
  · intro c nz equal
    exact (nz (equal.symm.trans cleared)).elim

/-- Native sync clears the old saved currency. No other transient word, posted delta,
or manager storage word moves on its single segment. -/
theorem segmentRulesAt_sync_native {F : Frame.Run.Node}
    (sel : managerSelectorWord F.start.context = Nat.toU256 0xa5841194)
    (native : Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0) = 0) : SegmentRulesAt F := by
  intro S prev n m G frame finished static sized start finish pri keep kp ps rcp code apart fresh parse rel
  rcases manager_sync_path frame finished sized sel with ⟨stop, run, quiet, store⟩ | ⟨nz, _⟩
  · exact sync_native_segment run quiet store S prev n m G frame finished static sized start finish pri keep kp ps rcp
      code apart fresh parse rel
  · exact (nz native).elim

end Blanc.V4.Proof

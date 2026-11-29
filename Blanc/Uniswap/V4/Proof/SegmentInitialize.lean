import Blanc.Lift.UniswapV4.PoolManager.InitializeSpine
import Blanc.Lift.UniswapV4.PoolManager.DispatchCoverage
import Blanc.Lift.UniswapV4.PoolManager.SwapStoreOrigin
import Blanc.Lift.StoreKeys
import Blanc.Uniswap.V4.Proof.SegmentQuietAccounting
import Blanc.Uniswap.V4.Proof.FeeAccrualFacts
import Blanc.Uniswap.V4.Proof.OwedEncoding
import Blanc.Uniswap.V4.Proof.StoreOrigin
import Blanc.Chain.MessageTransient
import Blanc.CL.Model.Export
import Blanc.Uniswap.V4.Proof.SegmentStart
import Blanc.Uniswap.V4.Proof.GrowthFrameWords

/-!
# Segment accounting for `PoolManager.initialize(PoolKey,uint160)` (`0x6276cbbe`)

Connects `initialize_spineHist` (`Blanc.Lift.UniswapV4.PoolManager.InitializeSpine`) to the
accounting rules of `Blanc.V4.Proof.SegmentRulesAt`.

1. **Quiet segments unconditionally**: any segment without an `SSTORE` node (including the prefix
   to `beforeInitialize` and the suffix from `afterInitialize` to `RETURN`) satisfies `RelOn` and
   `SegmentEffectStatic` unconditionally via `initialize_quiet_segmentRules`.
2. **All 8 `SegmentEffectStatic` clauses on `c12`**: on an `SSTORE` segment, `SSTORE` is unique and
   targets `poolBase key`, no `TSTORE` executes, `G' key` receives `Model.initPool` with zero
   potential, and all 8 `SegmentEffectStatic` clauses hold unconditionally given post-`RelOn`
   (`initialize_segmentEffect_of_relOn`).
3. **`SegmentRulesAt`**: on the `SSTORE` segment the pool is uninitialised at the start, so
   `RelOn`'s uninitialised branch (`PoolUninit`) reads every pool word that `slot0` does not hold as
   zero, and the masked store after the `SSTORE` refines `Model.initPool`
   (`segmentRulesAt_initialize`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Keys Blanc.Lift.UniswapV4.PoolManager

/-! ### Calldata selector -/

private theorem calldataSelector_initialize {ctx : CallContext}
    (hsel : managerSelectorWord ctx = Nat.toU256 0x6276cbbe) :
    calldataSelector ctx.calldata = selInitialize := by
  have hlt : calldataSelector ctx.calldata < 2 ^ 32 := by
    unfold calldataSelector
    have hlen : ((ctx.calldata ++ List.replicate 4 0).take 4).length = 4 := by
      rw [List.length_take, List.length_append, List.length_replicate, Nat.min_eq_left (by omega)]
    obtain ⟨a, b, c, d, hbytes⟩ := List.length_eq_four.mp hlen
    rw [hbytes]
    change (Bytes.toU256.go 0 0 0 0 [0, 0, 0, 0, a, b, c, d]).toNat < _
    rw [Bytes.toU256_go_eight, UInt64.ofBytes_eq_halves]
    have hw (z : UInt32) : z.toUInt64.toNat = z.toNat := rfl
    simpa only [hw, show UInt32.ofBytes 0 0 0 0 = 0 from rfl, U256.toNat, U128.toNat,
      show (0 : UInt32).toUInt64 <<< 32 = 0 from rfl, UInt64.zero_or, Nat.zero_shiftLeft, Nat.zero_or,
      show (0 : UInt64).toNat = 0 from rfl] using UInt32.toNat_lt (UInt32.ofBytes a b c d)
  have hword : managerSelectorWord ctx = Nat.toU256 (calldataSelector ctx.calldata) :=
    calldataWord_shr_of_selector rfl hlt
  have heq := congrArg U256.toNat (hword.symm.trans hsel)
  rw [U256.toNat_toU256_of_lt (by omega), U256.toNat_toU256_of_lt (by decide), ← selInitialize_eq] at heq
  exact heq

private theorem init_call_pending_zero (ctx : CallContext) (sp : Spawn) (c : Address)
    (hsel : calldataSelector sp.child.message.context.calldata = HookCallback.beforeInitialize.selector ∨
      calldataSelector sp.child.message.context.calldata = HookCallback.afterInitialize.selector) :
    pendingOf c ctx (some sp) = 0 := by
  unfold pendingOf pendingAmount
  dsimp only
  split
  · rfl
  · rcases hsel with h | h <;> rw [h]
    · rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel)]
    · rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel)]

private theorem init_call_openedAllow_zero (ctx : CallContext) (sp : Spawn) (c : Address)
    (hv : sp.child.message.context.value = 0)
    (hsel : calldataSelector sp.child.message.context.calldata = HookCallback.beforeInitialize.selector ∨
      calldataSelector sp.child.message.context.calldata = HookCallback.afterInitialize.selector) :
    openedAllow c ctx (some sp) = 0 := by
  unfold openedAllow
  dsimp only
  by_cases hc : c = 0
  · rw [ite_eq_left hc]
    split
    · rw [hv]; rfl
    · rfl
  · rw [ite_eq_right hc]
    unfold transferAmount?
    dsimp only
    have hns : calldataSelector sp.child.message.context.calldata ≠ selTransfer := by
      rcases hsel with h | h <;> rw [h] <;> decide +kernel
    cases sp.child.message.kind with
    | create => rfl
    | call =>
      dsimp only
      rw [ite_eq_right (fun h => hns h.2.2.2.2)]
      rfl

/-! ### Spine, preimage containment, transient preservation, and unique `SSTORE` -/

private theorem segStartDone_mem_spine {F n : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (hs : SegStartDone F prev n) : n ∈ Frame.Run.spine F.run := by
  rcases hs with ⟨_, rfl⟩ | ⟨c, _, hc, _, hpn⟩ | ⟨_, hn, _⟩
  · exact mem_spine_self _
  · obtain ⟨P, hP⟩ := spine_split_of_mem hc
    change Frame.Run.spine F.run = P ++ Frame.Run.spine c.run at hP
    rw [hP, spine_of_parentNext_some hpn]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (mem_spine_self n))
  · exact hn

private theorem spine_context_eq {F w : Frame.Run.Node} (hw : w ∈ Frame.Run.spine F.run) :
    w.start.context = F.start.context := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hw
  clear hw
  induction k generalizing F with
  | zero =>
    rw [spine_zero] at hk
    obtain ⟨rfl⟩ := Option.some.inj hk
    rfl
  | succ k ih =>
    cases hpn : F.parentNext with
    | none =>
      rw [spine_of_parentNext_none hpn, List.getElem?_cons_succ, List.getElem?_nil] at hk
      cases hk
    | some nx =>
      rw [spine_of_parentNext_some hpn, List.getElem?_cons_succ] at hk
      exact (ih hk).trans (parentNext_context hpn)

private theorem segNodes_step {n nx m : Frame.Run.Node}
    (hpn : n.parentNext = some nx) (hm : m ∈ Frame.Run.spine nx.run) :
    segNodes n m = n :: segNodes nx m := by
  unfold segNodes
  rw [spine_of_parentNext_some hpn, List.length_cons]
  have hle : (Frame.Run.spine m.run).length ≤ (Frame.Run.spine nx.run).length := by
    obtain ⟨P, hP⟩ := spine_split_of_mem hm
    change Frame.Run.spine nx.run = P ++ Frame.Run.spine m.run at hP
    rw [hP, List.length_append]
    exact Nat.le_add_left _ _
  have hsub : (Frame.Run.spine nx.run).length + 1 - (Frame.Run.spine m.run).length + 1 =
      ((Frame.Run.spine nx.run).length - (Frame.Run.spine m.run).length + 1) + 1 := by omega
  rw [hsub, List.take_succ_cons]

private theorem segNodes_self_eq {m : Frame.Run.Node} : segNodes m m = [m] := by
  unfold segNodes
  rw [Nat.sub_self, Nat.zero_add]
  cases hpn : m.parentNext with
  | none => rw [spine_of_parentNext_none hpn]; rfl
  | some nx => rw [spine_of_parentNext_some hpn]; rfl

private theorem segNodes_mem_pair :
    ∀ len (n m : Frame.Run.Node),
      (Frame.Run.spine n.run).length ≤ len →
      m ∈ Frame.Run.spine n.run →
      ∀ x ∈ segNodes n m, x ∈ Frame.Run.spine n.run ∧ m ∈ Frame.Run.spine x.run
  | 0, n, m, hl, hm, _, _ => by
    rw [Nat.le_zero, List.length_eq_zero_iff] at hl
    rw [hl] at hm; cases hm
  | k + 1, n, m, hl, hm, x, hx => by
    by_cases hmn : m = n
    · subst hmn
      rw [segNodes_self_eq, List.mem_singleton] at hx
      subst hx
      exact ⟨hm, hm⟩
    · cases hpn : n.parentNext with
      | none =>
        rw [spine_of_parentNext_none hpn, List.mem_singleton] at hm
        exact absurd hm hmn
      | some nx =>
        have hmx : m ∈ Frame.Run.spine nx.run := by
          rw [spine_of_parentNext_some hpn] at hm
          exact (List.mem_cons.mp hm).resolve_left hmn
        rw [segNodes_step hpn hmx, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ⟨mem_spine_self _, hm⟩
        · have ih := segNodes_mem_pair k nx m
            (by rw [spine_of_parentNext_some hpn, List.length_cons] at hl; omega)
            hmx x hx'
          exact ⟨by rw [spine_of_parentNext_some hpn]; exact List.mem_cons_of_mem _ ih.1, ih.2⟩

private theorem segNodes_split_at :
    ∀ len (n m ss ssNext : Frame.Run.Node),
      (Frame.Run.spine n.run).length ≤ len →
      m ∈ Frame.Run.spine n.run →
      ss ∈ segNodes n m → ss.parentNext = some ssNext → ss ≠ m →
      m ∈ Frame.Run.spine ssNext.run ∧
        segNodes n m = segNodes n ss ++ segNodes ssNext m
  | 0, n, m, _, _, hl, hm, _, _, _ => by
    rw [Nat.le_zero, List.length_eq_zero_iff] at hl; rw [hl] at hm; cases hm
  | k + 1, n, m, ss, ssNext, hl, hm, hss, hpn, hne => by
    by_cases hmn : m = n
    · subst hmn
      rw [segNodes_self_eq, List.mem_singleton] at hss
      exact absurd hss hne
    · by_cases hsn : ss = n
      · subst hsn
        have hmx : m ∈ Frame.Run.spine ssNext.run := by
          rw [spine_of_parentNext_some hpn, List.mem_cons] at hm
          exact hm.resolve_left hmn
        rw [segNodes_step hpn hmx, segNodes_self_eq, List.singleton_append]
        exact ⟨hmx, rfl⟩
      · cases hpn_n : n.parentNext with
        | none =>
          rw [spine_of_parentNext_none hpn_n, List.mem_singleton] at hm
          exact absurd hm hmn
        | some nx =>
          have hmx : m ∈ Frame.Run.spine nx.run := by
            rw [spine_of_parentNext_some hpn_n] at hm
            exact (List.mem_cons.mp hm).resolve_left hmn
          have hssx : ss ∈ segNodes nx m := by
            rw [segNodes_step hpn_n hmx, List.mem_cons] at hss
            exact hss.resolve_left hsn
          have hss_sp := (segNodes_mem_pair k nx m
            (by rw [spine_of_parentNext_some hpn_n, List.length_cons] at hl; omega)
            hmx ss hssx).1
          obtain ⟨hm_next, heq⟩ := segNodes_split_at k nx m ss ssNext
            (by rw [spine_of_parentNext_some hpn_n, List.length_cons] at hl; omega)
            hmx hssx hpn hne
          refine ⟨hm_next, ?_⟩
          rw [segNodes_step hpn_n hmx, segNodes_step hpn_n hss_sp, heq, List.cons_append]

private theorem segNodes_prefix_ne {a ss m x : Frame.Run.Node}
    (hm : m ∈ Frame.Run.spine a.run) (hss : ss ∈ segNodes a m) (hne : ss ≠ m)
    (hx : x ∈ segNodes a ss) : x ∈ segNodes a m ∧ x ≠ m := by
  have hsp_ss := segNodes_mem_pair _ a m (Nat.le_refl _) hm ss hss
  cases hpn : ss.parentNext with
  | none =>
    rw [spine_of_parentNext_none hpn, List.mem_singleton] at hsp_ss
    exact absurd hsp_ss.2.symm hne
  | some ssNext =>
    obtain ⟨hm_next, heq⟩ := segNodes_split_at _ a m ss ssNext (Nat.le_refl _) hm hss hpn hne
    refine ⟨by rw [heq]; exact List.mem_append_left _ hx, ?_⟩
    intro hxm
    subst hxm
    have hsp_x := segNodes_mem_pair _ a ss (Nat.le_refl _) hsp_ss.1 x hx
    obtain ⟨P1, hP1⟩ := spine_split_of_mem hsp_x.2
    obtain ⟨P2, hP2⟩ := spine_split_of_mem hm_next
    change Frame.Run.spine x.run = P1 ++ Frame.Run.spine ss.run at hP1
    change Frame.Run.spine ssNext.run = P2 ++ Frame.Run.spine x.run at hP2
    have h1 := congrArg List.length hP1
    have h2 := congrArg List.length hP2
    have h3 : (Frame.Run.spine ss.run).length = (Frame.Run.spine ssNext.run).length + 1 := by
      rw [spine_of_parentNext_some hpn, List.length_cons]
    simp only [List.length_append] at h1 h2
    omega

private theorem segEndN_isRanCall_false {n m x : Frame.Run.Node} (hend : SegEndN n m)
    (hx : x ∈ segNodes n m) (hne : x ≠ m) : IsRanCall x = false := by
  have hsp := segNodes_mem_pair _ n m (Nat.le_refl _) hend.1 x hx
  rcases hend.2.2.2 x hsp.1 hsp.2 hne with h | ⟨-, hd⟩
  · cases hc : IsCallNode x
    · unfold IsCallNode at hc
      unfold IsRanCall
      cases ht : x.head
      all_goals simp only [ht, Frame.Run.Head.spawned?, Option.isSome] at hc ⊢
      all_goals cases hc
    · rw [hc, Bool.true_or] at h; cases h
  · unfold IsDoneCall at hd
    unfold IsRanCall
    cases ht : x.head
    all_goals simp only [ht] at hd ⊢
    all_goals cases hd

private theorem node_step_transient {n nx : Frame.Run.Node}
    (hpn : n.parentNext = some nx) (hnr : IsRanCall n = false) (hnt : ¬ IsTStoreNode n) :
    nx.start.state.world.transientStorage = n.start.state.world.transientStorage := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd => cases hpn
  | callRan => cases hnr
  | callDone hs he hres rest =>
    exact parentNext_callDone_transient rfl hpn
  | next hs rest =>
    have hnx : nx = ⟨_, out, rest⟩ := (Option.some.inj hpn).symm
    subst nx
    unfold step at hs
    cases hop : r.getOp with
    | none => rw [hop] at hs; cases hs
    | some op =>
      rw [hop] at hs
      cases op with
      | halt l => simp only [Except.map] at hs; split at hs <;> cases hs
      | jump j =>
        have keeps := JumpOp.runCore_wk (R := fun _ τ => τ = r.state.world.transientStorage)
          r.pc r.context rfl j
        simp only [JumpOp.step] at hs
        split at hs
        · cases hs
        · rename_i p next he
          rw [he] at keeps
          cases hs
          exact keeps
      | next nop =>
        have hok := Except.ok.inj hs
        cases nop with
        | message m =>
          have keeps : StepWK (fun _ τ => τ = r.state.world.transientStorage)
              (NextOp.step r (.message m)) :=
            MessageOp.Outcome.toStep_wk
              (MessageOp.step_wkg r.context ⟨fun _ _ _ h _ => h⟩ r.state rfl m)
          rw [hok] at keeps
          exact keeps
        | plain p =>
          have hrun : NextOp.Run r.context r.state (.plain p) _ := ⟨r.pc, _, Or.inl hok⟩
          exact Blanc.Lift.Keys.NextOp.Run.transient_eq (fun _ => NextOp.noConfusion)
            (fun h => hnt (by unfold IsTStoreNode; change r.getOp = _; rw [hop, h])) hrun
        | push bs a =>
          have hrun : NextOp.Run r.context r.state (.push bs a) _ := ⟨r.pc, _, Or.inl hok⟩
          exact Blanc.Lift.Keys.NextOp.Run.transient_eq (fun _ => NextOp.noConfusion)
            NextOp.noConfusion hrun
        | dupn a =>
          have hrun : NextOp.Run r.context r.state (.dupn a) _ := ⟨r.pc, _, Or.inl hok⟩
          exact Blanc.Lift.Keys.NextOp.Run.transient_eq (fun _ => NextOp.noConfusion)
            NextOp.noConfusion hrun
        | swapn a =>
          have hrun : NextOp.Run r.context r.state (.swapn a) _ := ⟨r.pc, _, Or.inl hok⟩
          exact Blanc.Lift.Keys.NextOp.Run.transient_eq (fun _ => NextOp.noConfusion)
            NextOp.noConfusion hrun
        | exchange a =>
          have hrun : NextOp.Run r.context r.state (.exchange a) _ := ⟨r.pc, _, Or.inl hok⟩
          exact Blanc.Lift.Keys.NextOp.Run.transient_eq (fun _ => NextOp.noConfusion)
            NextOp.noConfusion hrun

private theorem segment_transient_eq_aux :
    ∀ len (n m : Frame.Run.Node),
      (Frame.Run.spine n.run).length ≤ len →
      m ∈ Frame.Run.spine n.run →
      (∀ x ∈ segNodes n m, x ≠ m → IsRanCall x = false) →
      (∀ x ∈ segNodes n m, x ≠ m → ¬ IsTStoreNode x) →
      m.start.state.world.transientStorage = n.start.state.world.transientStorage
  | 0, n, m, hl, hm, _, _ => by
    rw [Nat.le_zero, List.length_eq_zero_iff] at hl; rw [hl] at hm; cases hm
  | k + 1, n, m, hl, hm, hnr, hnt => by
    by_cases hmn : m = n
    · subst hmn; rfl
    · cases hpn : n.parentNext with
      | none =>
        rw [spine_of_parentNext_none hpn, List.mem_singleton] at hm
        exact absurd hm hmn
      | some nx =>
        have hmx : m ∈ Frame.Run.spine nx.run := by
          rw [spine_of_parentNext_some hpn] at hm
          exact (List.mem_cons.mp hm).resolve_left hmn
        have hseg := segNodes_step hpn hmx
        have hself : n ∈ segNodes n m := by rw [hseg]; exact List.mem_cons_self
        have hstep := node_step_transient hpn (hnr n hself (Ne.symm hmn)) (hnt n hself (Ne.symm hmn))
        have ih := segment_transient_eq_aux k nx m
          (by rw [spine_of_parentNext_some hpn, List.length_cons] at hl; omega)
          hmx (fun x hx hne => hnr x (by rw [hseg]; exact List.mem_cons_of_mem _ hx) hne)
          (fun x hx hne => hnt x (by rw [hseg]; exact List.mem_cons_of_mem _ hx) hne)
        exact ih.trans hstep

private theorem segPrefix_sload_eq :
    ∀ len (n m : Frame.Run.Node) {k : U256},
      (Frame.Run.spine n.run).length ≤ len →
      m ∈ Frame.Run.spine n.run →
      (n.start.state.world.state.get manager).code.size ≠ 0 →
      (∀ x ∈ segNodes n m, x ≠ m → IsRanCall x = false) →
      (∀ x ∈ segNodes n m, x ≠ m → ¬ IsSStoreNode x) →
      (m.start.state.world.state.get manager).storage.get k =
        (n.start.state.world.state.get manager).storage.get k ∧
        (m.start.state.world.state.get manager).code.size ≠ 0
  | 0, n, m, _, hl, hm, _, _, _ => by
    rw [Nat.le_zero, List.length_eq_zero_iff] at hl; rw [hl] at hm; cases hm
  | len + 1, n, m, k, hl, hm, hcode, hnr, hnss => by
    by_cases hmn : m = n
    · subst hmn; exact ⟨rfl, hcode⟩
    · cases hpn : n.parentNext with
      | none =>
        rw [spine_of_parentNext_none hpn, List.mem_singleton] at hm
        exact absurd hm hmn
      | some nx =>
        have hmx : m ∈ Frame.Run.spine nx.run := by
          rw [spine_of_parentNext_some hpn] at hm
          exact (List.mem_cons.mp hm).resolve_left hmn
        have hseg := segNodes_step hpn hmx
        have hself : n ∈ segNodes n m := by rw [hseg]; exact List.mem_cons_self
        have hnr_n := hnr n hself (Ne.symm hmn)
        have hnss_n := hnss n hself (Ne.symm hmn)
        have hstep_sl : (nx.start.state.world.state.get manager).storage.get k =
            (n.start.state.world.state.get manager).storage.get k ∧
            (nx.start.state.world.state.get manager).code.size ≠ 0 := by
          rcases n with ⟨r, out, run⟩
          cases run with
          | halt | callDoneEnd | callRanEnd => cases hpn
          | callRan => cases hnr_n
          | callDone hs he hres rest =>
            have hk := parentNext_done_keeps (a := manager) rfl hpn (protected_of_code hcode)
            exact ⟨by simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn; subst nx; exact congrArg (·.get k) hk.storage,
              by simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn; subst nx; rw [hk.code]; exact hcode⟩
          | next hs rest =>
            have hnx : nx = ⟨_, out, rest⟩ := (Option.some.inj hpn).symm
            subst nx
            refine ⟨step_next_sload_eq_of_ne hcode hs (fun h _ _ => hnss_n ⟨h, _, _, rfl⟩), ?_⟩
            have hc := step_code hcode hs
            dsimp only [StepCode] at hc
            rw [hc]
            exact hcode
        have ih := segPrefix_sload_eq len nx m (k := k)
          (by rw [spine_of_parentNext_some hpn, List.length_cons] at hl; omega)
          hmx hstep_sl.2
          (fun x hx hne => hnr x (by rw [hseg]; exact List.mem_cons_of_mem _ hx) hne)
          (fun x hx hne => hnss x (by rw [hseg]; exact List.mem_cons_of_mem _ hx) hne)
        exact ⟨ih.1.trans hstep_sl.1, ih.2⟩

private theorem first_sstore_of_exists :
    ∀ len (n m : Frame.Run.Node),
      (Frame.Run.spine n.run).length ≤ len →
      m ∈ Frame.Run.spine n.run →
      (∃ w ∈ segNodes n m, w ≠ m ∧ IsSStoreNode w) →
      ∃ ss ∈ segNodes n m, ss ≠ m ∧ IsSStoreNode ss ∧
        ∀ x ∈ segNodes n ss, x ≠ ss → ¬ IsSStoreNode x
  | 0, n, m, hl, hm, _ => by
    rw [Nat.le_zero, List.length_eq_zero_iff] at hl; rw [hl] at hm; cases hm
  | len + 1, n, m, hl, hm, hex => by
    by_cases hmn : m = n
    · subst hmn
      rcases hex with ⟨w, hw, hne, _⟩
      rw [segNodes_self_eq, List.mem_singleton] at hw
      exact absurd hw hne
    · cases hpn : n.parentNext with
      | none =>
        rw [spine_of_parentNext_none hpn, List.mem_singleton] at hm
        exact absurd hm hmn
      | some nx =>
        have hmx : m ∈ Frame.Run.spine nx.run := by
          rw [spine_of_parentNext_some hpn] at hm
          exact (List.mem_cons.mp hm).resolve_left hmn
        have hseg := segNodes_step hpn hmx
        by_cases hss_n : IsSStoreNode n
        · refine ⟨n, by rw [hseg]; exact List.mem_cons_self, Ne.symm hmn, hss_n, ?_⟩
          intro x hx hne
          rw [segNodes_self_eq, List.mem_singleton] at hx
          exact absurd hx hne
        · have hex' : ∃ w ∈ segNodes nx m, w ≠ m ∧ IsSStoreNode w := by
            rcases hex with ⟨w, hw, hne, hss⟩
            rw [hseg, List.mem_cons] at hw
            rcases hw with rfl | hw'
            · exact absurd hss hss_n
            · exact ⟨w, hw', hne, hss⟩
          obtain ⟨ss, hss_mem, hne, hss, hfirst⟩ := first_sstore_of_exists len nx m
            (by rw [spine_of_parentNext_some hpn, List.length_cons] at hl; omega) hmx hex'
          refine ⟨ss, by rw [hseg]; exact List.mem_cons_of_mem _ hss_mem, hne, hss, ?_⟩
          have hss_sp := (segNodes_mem_pair _ nx m (Nat.le_refl _) hmx ss hss_mem).1
          rw [segNodes_step hpn hss_sp]
          intro x hx hne_ss
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact hss_n
          · exact hfirst x hx' hne_ss

private theorem sstoreNode_post_world {ss ssNext : Frame.Run.Node}
    (hss : IsSStoreNode ss) (hpn : ss.parentNext = some ssNext)
    (hrec : ss.start.context.recipient = manager)
    (hcode : (ss.start.state.world.state.get manager).code.size ≠ 0) :
    (ssNext.start.state.world.state.get manager).storage.get (SStoreKey ss) = SStoreVal ss ∧
      (∀ k', k' ≠ SStoreKey ss →
        (ssNext.start.state.world.state.get manager).storage.get k' =
          (ss.start.state.world.state.get manager).storage.get k') ∧
      (ssNext.start.state.world.state.get manager).code.size ≠ 0 := by
  rcases ss with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd | callDone | callRan =>
    obtain ⟨_, _, _, hh⟩ := hss; simp only [Frame.Run.Node.head] at hh; cases hh
  | next hs rest =>
    have hnx : ssNext = ⟨_, out, rest⟩ := (Option.some.inj hpn).symm
    have hop := hss.1
    dsimp only at hrec
    have hs_next : NextOp.step r (.plain .sstore) = .next ssNext.start.pc ssNext.start.state := by
      rw [hnx]
      rw [step_of_next hop] at hs
      exact Except.ok.inj hs
    have hrun : NextOp.Run r.context r.state (.plain .sstore) ssNext.start.state :=
      ⟨r.pc, ssNext.start.pc, Or.inl hs_next⟩
    obtain ⟨_, h0⟩ := nodeRun_plain (NodeRun.of_nextOpRun hrun)
    simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftStore] at h0
    split at h0
    · cases h0
    · rename_i m t hm
      obtain ⟨k, v, rst, -, hstk, -⟩ := SstoreRow.step_ok hm
      have hst : r.state.stack = k :: v :: rst := hstk
      obtain ⟨_, _, _, hst_self, hst_ne, _, _⟩ := step_sstore_world hst hrun
      have hk : SStoreKey ⟨r, out, .next hs rest⟩ = k := by unfold SStoreKey; rw [hst]; rfl
      have hv : SStoreVal ⟨r, out, .next hs rest⟩ = v := by unfold SStoreVal; rw [hst]; rfl
      have hcr : (r.state.world.state.get r.context.recipient).code.size ≠ 0 := by
        dsimp only at hcode; rwa [← hrec] at hcode
      have hc := step_code hcr hs
      dsimp only [StepCode] at hc
      subst ssNext
      rw [hk, hv, ← hrec]
      exact ⟨hst_self, hst_ne, by rw [hc]; exact hcr⟩

private theorem slot0Initialized_sqrtPrice_pos {keyFee : Nat} {ts : Int} {w : U256}
    (hs : Slot0Initialized keyFee ts w) : 0 < bits w.toNat 0 160 := by
  rcases hs with ⟨pool, hinit, hsp, -⟩
  have hmin : 0 < Blanc.CL.TickMath.minSqrtPrice := by decide
  have hpr := (Blanc.CL.Model.initPool_wellFormed hinit).1.price.1
  rw [hsp] at hpr
  omega

private theorem init_segment_sstore_cases {F : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {n m : Frame.Run.Node} {key : PoolKey}
    (hh : SpineHist (initializeOb key) [] F)
    (hrec : F.start.context.recipient = manager)
    (hstart : SegStartDone F prev n) (hend : SegEndN n m)
    (hcode : ((nodeWorldN n).state.get manager).code.size ≠ 0) :
    (∀ w ∈ segNodes n m, w ≠ m → ¬ IsSStoreNode w) ∨
      ∃ ss ssNext, ss ∈ segNodes n m ∧ ss ≠ m ∧ IsSStoreNode ss ∧ ss.parentNext = some ssNext ∧
        m ∈ Frame.Run.spine ssNext.run ∧
        segNodes n m = segNodes n ss ++ segNodes ssNext m ∧
        (∀ w ∈ segNodes n ss, w ≠ ss → ¬ IsSStoreNode w) ∧
        (∀ w ∈ segNodes ssNext m, w ≠ m → ¬ IsSStoreNode w) ∧
        SStoreKey ss = Nat.toU256 (poolBase key) ∧
        sqrtPrice ss.start.state.world key = 0 ∧
        Slot0Initialized key.fee.toNat key.tickSpacing.val (SStoreVal ss) ∧
        key.currency0.toU256.toNat < key.currency1.toU256.toNat := by
  by_cases hno : ∀ w ∈ segNodes n m, w ≠ m → ¬ IsSStoreNode w
  · exact Or.inl hno
  · have hex : ∃ w ∈ segNodes n m, w ≠ m ∧ IsSStoreNode w := by
      rcases Classical.not_forall.mp hno with ⟨w, hw⟩
      rcases Classical.not_imp.mp hw with ⟨hwm, hw2⟩
      rcases Classical.not_imp.mp hw2 with ⟨hne, hss⟩
      exact ⟨w, hwm, hne, Classical.not_not.mp hss⟩
    obtain ⟨ss, hss_mem, hss_ne, hss, hfirst⟩ := first_sstore_of_exists _ n m (Nat.le_refl _) hend.1 hex
    have hss_sp := segNodes_mem_pair _ n m (Nat.le_refl _) hend.1 ss hss_mem
    obtain ⟨Pn, hPn⟩ := spine_split_of_mem (segStartDone_mem_spine hstart)
    have hss_F : ss ∈ Frame.Run.spine F.run := by
      change Frame.Run.spine F.run = Pn ++ Frame.Run.spine n.run at hPn
      rw [hPn]
      exact List.mem_append_right _ hss_sp.1
    obtain ⟨_, _, hat⟩ := hh.mem hss_F
    obtain ⟨_, hkey, hsqrt0, hslot, hord⟩ := hat.1 hss
    cases hpn : ss.parentNext with
    | none =>
      rw [spine_of_parentNext_none hpn, List.mem_singleton] at hss_sp
      exact absurd hss_sp.2.symm hss_ne
    | some ssNext =>
      obtain ⟨hm_ssNext, hsplit⟩ := segNodes_split_at _ n m ss ssNext (Nat.le_refl _) hend.1 hss_mem hpn hss_ne
      have hss_code : (ss.start.state.world.state.get manager).code.size ≠ 0 :=
        (segPrefix_sload_eq _ n ss (k := SStoreKey ss) (Nat.le_refl _) hss_sp.1 hcode
          (fun x hx _ => by
            obtain ⟨hx_m, hx_ne_m⟩ := segNodes_prefix_ne hend.1 hss_mem hss_ne hx
            exact segEndN_isRanCall_false hend hx_m hx_ne_m)
          hfirst).2
      have hss_rec : ss.start.context.recipient = manager :=
        (congrArg CallContext.recipient (spine_context_eq hss_F)).trans hrec
      obtain ⟨hpost_eq, _, hssNext_code⟩ := sstoreNode_post_world hss hpn hss_rec hss_code
      have hno_after : ∀ w ∈ segNodes ssNext m, w ≠ m → ¬ IsSStoreNode w := by
        by_contra hcon
        have hex2 : ∃ w ∈ segNodes ssNext m, w ≠ m ∧ IsSStoreNode w := by
          rcases Classical.not_forall.mp hcon with ⟨w, hw⟩
          rcases Classical.not_imp.mp hw with ⟨hwm, hw2⟩
          rcases Classical.not_imp.mp hw2 with ⟨hne, hss2⟩
          exact ⟨w, hwm, hne, Classical.not_not.mp hss2⟩
        obtain ⟨ss2, hss2_mem, hss2_ne, hss2, hfirst2⟩ :=
          first_sstore_of_exists _ ssNext m (Nat.le_refl _) hm_ssNext hex2
        have hss2_sp := segNodes_mem_pair _ ssNext m (Nat.le_refl _) hm_ssNext ss2 hss2_mem
        have hss2_F : ss2 ∈ Frame.Run.spine F.run := by
          change Frame.Run.spine F.run = Pn ++ Frame.Run.spine n.run at hPn
          rw [hPn]
          exact List.mem_append_right _
            ((segNodes_mem_pair _ n m (Nat.le_refl _) hend.1 ss2
              (by rw [hsplit]; exact List.mem_append_right _ hss2_mem)).1)
        obtain ⟨_, _, hat2⟩ := hh.mem hss2_F
        obtain ⟨_, _, hsqrt0_2, _, _⟩ := hat2.1 hss2
        have hnr2 : ∀ x ∈ segNodes ssNext ss2, x ≠ ss2 → IsRanCall x = false := fun x hx hne => by
          obtain ⟨hx_m, hx_ne_m⟩ := segNodes_prefix_ne hm_ssNext hss2_mem hss2_ne hx
          exact segEndN_isRanCall_false hend (by rw [hsplit]; exact List.mem_append_right _ hx_m) hx_ne_m
        have hsl_ss2 := (segPrefix_sload_eq _ ssNext ss2 (k := Nat.toU256 (poolBase key))
          (Nat.le_refl _) hss2_sp.1 hssNext_code hnr2 hfirst2).1
        have hpost_pb : (ssNext.start.state.world.state.get manager).storage.get (Nat.toU256 (poolBase key)) =
            SStoreVal ss := by
          rw [← hkey, hpost_eq]
        rw [hpost_pb] at hsl_ss2
        have hsq : sqrtPrice ss2.start.state.world key = bits (SStoreVal ss).toNat 0 160 := by
          unfold sqrtPrice slot0 sload
          rw [hsl_ss2]
        rw [hsqrt0_2] at hsq
        exact Nat.ne_of_gt (slot0Initialized_sqrtPrice_pos hslot) hsq.symm
      exact Or.inr ⟨ss, ssNext, hss_mem, hss_ne, hss, hpn, hm_ssNext, hsplit, hfirst, hno_after,
        hkey, hsqrt0, hslot, hord⟩

/-! ### `PreApart` non-collision and `Slot0Initialized` readback -/

private theorem slot0Initialized_pool_fields {w : World} {key : PoolKey} {val : U256}
    (hsload : sload manager w (poolBase key) = val.toNat)
    (hslot : Slot0Initialized key.fee.toNat key.tickSpacing.val val) :
    ∃ pool : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW,
      Blanc.CL.Model.initPool key.fee.toNat key.tickSpacing.val (sqrtPrice w key) = some pool ∧
      sqrtPrice w key = pool.sqrtPrice ∧
      Blanc.V4.tick w key = pool.tick ∧
      protocolFee w key = pool.protocolFee ∧
      pool.protocolFee = 0 ∧
      lpFee w key = pool.lpFee := by
  rcases hslot with ⟨pool, hinit, hsp, htk, hpf, hpf0, hlp⟩
  have hsq : sqrtPrice w key = bits val.toNat 0 160 := by
    unfold sqrtPrice slot0; rw [hsload]
  have hti : Blanc.V4.tick w key = Blanc.CL.wrapI 24 (bits val.toNat 160 24) := by
    unfold Blanc.V4.tick slot0; rw [hsload]
  have hpr : protocolFee w key = bits val.toNat 184 24 := by
    unfold protocolFee slot0; rw [hsload]
  have hlf : lpFee w key = bits val.toNat 208 24 := by
    unfold lpFee slot0; rw [hsload]
  exact ⟨pool, hsq ▸ hsp ▸ hinit, hsq.trans hsp.symm, hti.trans htk.symm,
    hpr.trans hpf.symm, hpf.trans hpf0, hlf.trans hlp.symm⟩

private theorem wordAt_poolPre_one (key : PoolKey) : wordAt (poolPre key) 1 = 6 := by
  unfold poolPre mapPre wordOf
  rw [← List.append_nil (Nat.toU256 6).toBytes, wordAt_append_succ (U256.length_toBytes _) _ 0,
    wordAt_toBytes_append, U256.toNat_toU256_of_lt (by decide)]

private theorem wordAt_tickPre_one (k : PoolKey) (t : Int) :
    wordAt (tickPre k t) 1 = hashSlot (poolPre k) 4 := by
  unfold tickPre mapPre intWord wordOf
  rw [← List.append_nil (Nat.toU256 ((poolBase k + 4) % 2 ^ 256)).toBytes,
    wordAt_append_succ (U256.length_toBytes _) _ 0, wordAt_toBytes_append,
    U256.toNat_toU256_of_lt (Nat.mod_lt _ (by decide)), ← poolBase_add k 4]

private theorem wordAt_bitmapPre_one (k : PoolKey) (pos : Int) :
    wordAt (bitmapPre k pos) 1 = hashSlot (poolPre k) 5 := by
  unfold bitmapPre mapPre intWord wordOf
  rw [← List.append_nil (Nat.toU256 ((poolBase k + 5) % 2 ^ 256)).toBytes,
    wordAt_append_succ (U256.length_toBytes _) _ 0, wordAt_toBytes_append,
    U256.toNat_toU256_of_lt (Nat.mod_lt _ (by decide)), ← poolBase_add k 5]

private theorem wordAt_positionPre_one (k : PoolKey) (p : Blanc.CL.Model.V4KeyW) :
    wordAt (positionPre (posOf k p)) 1 = hashSlot (poolPre k) 6 := by
  unfold positionPre posOf mapPre wordOf
  dsimp only
  rw [← List.append_nil (Nat.toU256 ((poolBase k + 6) % 2 ^ 256)).toBytes,
    wordAt_append_succ (U256.length_toBytes _) _ 0, wordAt_toBytes_append,
    U256.toNat_toU256_of_lt (Nat.mod_lt _ (by decide)), ← poolBase_add k 6]

private theorem poolPre_ne_feesPre (key : PoolKey) (c : Address) : poolPre key ≠ feesPre c := by
  intro h
  have hw := congrArg (fun x => wordAt x 1) h
  have h2 : wordAt (feesPre c) 1 = 1 := by
    unfold feesPre mapPre addrWord wordOf
    rw [← List.append_nil (Nat.toU256 1).toBytes, wordAt_append_succ (U256.length_toBytes _) _ 0,
      wordAt_toBytes_append, U256.toNat_toU256_of_lt (by decide)]
  rw [wordAt_poolPre_one key, h2] at hw
  cases hw

private theorem poolPre_ne_claimOuterPre {P : List Bytes} (apart : PreApart (P ++ constantPres))
    (key : PoolKey) {h : Address} (hh : h ∈ claimHoldersOf P) (c : Address) :
    poolPre key ≠ claimOuterPre h c := by
  have hi : claimInnerPre h ∈ P := by
    unfold claimHoldersOf at hh
    rw [List.mem_dedup] at hh
    obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp hh
    by_cases hp : x.length = 64 ∧ claimInnerPre (wordAddr (wordAt x 0)) = x
    · rw [ite_eq_left hp, Option.some.injEq] at he
      rw [he] at hp
      rw [hp.2]
      exact hx
    · rw [ite_eq_right hp] at he
      cases he
  intro heq
  have hw := congrArg (fun x => wordAt x 1) heq
  have h2 : wordAt (claimOuterPre h c) 1 = hashSlot (claimInnerPre h) 0 := by
    unfold claimOuterPre mapPre wordOf
    have hlt : keccakN (claimInnerPre h) < 2 ^ 256 := by
      unfold keccakN; exact U256.toNat_lt _
    rw [← List.append_nil (Nat.toU256 (keccakN (claimInnerPre h))).toBytes,
      wordAt_append_succ (U256.length_toBytes _) _ 0, wordAt_toBytes_append,
      U256.toNat_toU256_of_lt hlt]
    exact (hashSlot_zero_eq_keccakN _).symm
  rw [wordAt_poolPre_one key, h2] at hw
  exact apart.2 (claimInnerPre h) (List.mem_append_left _ hi) 0
    (List.mem_append_left _ (List.mem_range.mpr (by decide))) 6 (by decide) hw.symm

private theorem poolPre_ne_tickPre {P : List Bytes} (apart : PreApart (P ++ constantPres))
    (key k : PoolKey) (hk : poolPre k ∈ P) (t : Int) : poolPre key ≠ tickPre k t := by
  intro heq
  have hw := congrArg (fun x => wordAt x 1) heq
  rw [wordAt_poolPre_one key, wordAt_tickPre_one k t] at hw
  exact apart.2 (poolPre k) (List.mem_append_left _ hk) 4
    (List.mem_append_left _ (List.mem_range.mpr (by decide))) 6 (by decide) hw.symm

private theorem poolPre_ne_bitmapPre {P : List Bytes} (apart : PreApart (P ++ constantPres))
    (key k : PoolKey) (hk : poolPre k ∈ P) (pos : Int) : poolPre key ≠ bitmapPre k pos := by
  intro heq
  have hw := congrArg (fun x => wordAt x 1) heq
  rw [wordAt_poolPre_one key, wordAt_bitmapPre_one k pos] at hw
  exact apart.2 (poolPre k) (List.mem_append_left _ hk) 5
    (List.mem_append_left _ (List.mem_range.mpr (by decide))) 6 (by decide) hw.symm

private theorem poolPre_ne_positionPre {P : List Bytes} (apart : PreApart (P ++ constantPres))
    (key k : PoolKey) (hk : poolPre k ∈ P) (p : Blanc.CL.Model.V4KeyW) :
    poolPre key ≠ positionPre (posOf k p) := by
  intro heq
  have hw := congrArg (fun x => wordAt x 1) heq
  rw [wordAt_poolPre_one key, wordAt_positionPre_one k p] at hw
  exact apart.2 (poolPre k) (List.mem_append_left _ hk) 6
    (List.mem_append_left _ (List.mem_range.mpr (by decide))) 6 (by decide) hw.symm

private theorem poolPre_eq_implies_eq {P : List Bytes} (apart : PreApart (P ++ constantPres))
    {k key : PoolKey} (hk_id : k.idPre ∈ P) (_hk_base : poolPre k ∈ P)
    (hkey_id : key.idPre ∈ P) (_hkey_base : poolPre key ∈ P)
    (he : poolPre k = poolPre key) : k = key := by
  have hw := congrArg (fun x => wordAt x 0) he
  have hword : ∀ y : PoolKey, wordAt (poolPre y) 0 = hashSlot y.idPre 0 := fun y => by
    unfold poolPre mapPre wordOf
    have hlt : y.id < 2 ^ 256 := by unfold PoolKey.id keccakN; exact U256.toNat_lt _
    rw [wordAt_toBytes_append, U256.toNat_toU256_of_lt hlt]
    exact (hashSlot_zero_eq_keccakN _).symm
  rw [hword k, hword key] at hw
  have hid := apart.1 k.idPre (List.mem_append_left _ hk_id) key.idPre
    (List.mem_append_left _ hkey_id) 0 (List.mem_append_left _ (List.mem_range.mpr (by decide)))
    0 (List.mem_append_left _ (List.mem_range.mpr (by decide))) hw
  have heq := congrArg keyOfPre hid.1
  rwa [(keyOfPre_holds k).2, (keyOfPre_holds key).2] at heq

private theorem viewOn_poolStoreOn_other_pool {ext : List Bytes} {w₀ w₁ : World} {key k : PoolKey}
    (apart : PreApart (ext ++ constantPres))
    (hk : k ∈ poolKeysOf ext) (hkey_id : key.idPre ∈ ext) (hkey_base : poolPre key ∈ ext)
    (hne : k ≠ key)
    (hother : ∀ slot < 2 ^ 256, slot ≠ poolBase key → sload manager w₁ slot = sload manager w₀ slot) :
    viewOn ext w₁ k = viewOn ext w₀ k ∧ poolStoreOn ext w₁ k = poolStoreOn ext w₀ k := by
  obtain ⟨hk_id, hk_base⟩ := mem_poolKeysOf_iff.mp hk
  have hslot_ne : ∀ (x : Bytes) (j : Nat), j ∈ slotOffsets → x ≠ poolPre key →
      x ∈ ext → hashSlot x j ≠ poolBase key := fun x j hj hxne hx_mem he => by
    rw [poolBase] at he
    have := apart.1 x (List.mem_append_left _ hx_mem) (poolPre key)
      (List.mem_append_left _ hkey_base) j hj 0
      (List.mem_append_left _ (List.mem_range.mpr (by decide))) he
    exact hxne this.1
  have hpk_ne : poolPre k ≠ poolPre key := fun he =>
    hne (poolPre_eq_implies_eq apart hk_id hk_base hkey_id hkey_base he)
  have hbase_j : ∀ j < 4, hashSlot (poolPre k) j ≠ poolBase key := fun j hj =>
    hslot_ne (poolPre k) j (List.mem_append_left _ (List.mem_range.mpr (by omega))) hpk_ne hk_base
  have hj_lt : ∀ x j, hashSlot x j < 2 ^ 256 := fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos 256)
  have hslot0 : slot0 w₁ k = slot0 w₀ k := by
    unfold slot0 poolBase
    exact hother _ (hj_lt _ 0) (hbase_j 0 (by decide))
  have hfg0 : feeGrowthGlobal w₁ k 0 = feeGrowthGlobal w₀ k 0 := by
    unfold feeGrowthGlobal
    change sload manager w₁ ((poolBase k + 1) % 2 ^ 256) =
      sload manager w₀ ((poolBase k + 1) % 2 ^ 256)
    rw [poolBase_add]
    exact hother _ (hj_lt _ 1) (hbase_j 1 (by decide))
  have hfg1 : feeGrowthGlobal w₁ k 1 = feeGrowthGlobal w₀ k 1 := by
    unfold feeGrowthGlobal
    change sload manager w₁ ((poolBase k + 2) % 2 ^ 256) =
      sload manager w₀ ((poolBase k + 2) % 2 ^ 256)
    rw [poolBase_add]
    exact hother _ (hj_lt _ 2) (hbase_j 2 (by decide))
  have hliq : Blanc.V4.liquidity w₁ k = Blanc.V4.liquidity w₀ k := by
    unfold Blanc.V4.liquidity; rw [poolBase_add]
    exact congrArg (fun x => bits x 0 128) (hother _ (hj_lt _ 3) (hbase_j 3 (by decide)))
  have htk : ∀ t, tickPre k t ∈ ext → tickInfo w₁ k t = tickInfo w₀ k t := fun t ht => by
    have hne0 := hslot_ne (tickPre k t) 0 (List.mem_append_left _ (List.mem_range.mpr (by decide)))
      (poolPre_ne_tickPre apart key k hk_base t).symm ht
    have hne1 := hslot_ne (tickPre k t) 1 (List.mem_append_left _ (List.mem_range.mpr (by decide)))
      (poolPre_ne_tickPre apart key k hk_base t).symm ht
    have hne2 := hslot_ne (tickPre k t) 2 (List.mem_append_left _ (List.mem_range.mpr (by decide)))
      (poolPre_ne_tickPre apart key k hk_base t).symm ht
    unfold tickInfo
    rw [hother _ (hj_lt _ 0) hne0, hother _ (hj_lt _ 1) hne1, hother _ (hj_lt _ 2) hne2]
  have hbm : ∀ pos, bitmapPre k pos ∈ ext → bitmapWord w₁ k pos = bitmapWord w₀ k pos := fun pos hp => by
    have hne0 := hslot_ne (bitmapPre k pos) 0 (List.mem_append_left _ (List.mem_range.mpr (by decide)))
      (poolPre_ne_bitmapPre apart key k hk_base pos).symm hp
    unfold bitmapWord
    exact hother _ (hj_lt _ 0) hne0
  have hpos_fn : (poolStoreOn ext w₁ k).positions = (poolStoreOn ext w₀ k).positions := by
    funext p
    dsimp only [poolStoreOn]
    split <;> rename_i hp
    · have hne_p := (poolPre_ne_positionPre apart key k hk_base p).symm
      have hne0 := hslot_ne (positionPre (posOf k p)) 0
        (List.mem_append_left _ (List.mem_range.mpr (by decide))) hne_p hp.1
      have hne1 := hslot_ne (positionPre (posOf k p)) 1
        (List.mem_append_left _ (List.mem_range.mpr (by decide))) hne_p hp.1
      have hne2 := hslot_ne (positionPre (posOf k p)) 2
        (List.mem_append_left _ (List.mem_range.mpr (by decide))) hne_p hp.1
      have h0 := hother _ (hj_lt _ 0) hne0
      have h1 := hother _ (hj_lt _ 1) hne1
      have h2 := hother _ (hj_lt _ 2) hne2
      unfold positionLiquidity positionLast
      rw [show (1 + (0 : Fin 2).val) = 1 from rfl, show (1 + (1 : Fin 2).val) = 2 from rfl,
        h0, h1, h2]
    · rfl
  have hsp_v : Blanc.V4.sqrtPrice w₁ k = Blanc.V4.sqrtPrice w₀ k := by
    unfold Blanc.V4.sqrtPrice; rw [hslot0]
  have htk_v : Blanc.V4.tick w₁ k = Blanc.V4.tick w₀ k := by
    unfold Blanc.V4.tick; rw [hslot0]
  have hpf_v : protocolFee w₁ k = protocolFee w₀ k := by
    unfold protocolFee; rw [hslot0]
  have hlf_v : lpFee w₁ k = lpFee w₀ k := by
    unfold lpFee; rw [hslot0]
  have hbm_fn : (fun pos => if bitmapPre k pos ∈ ext then bitmapWord w₁ k pos else 0) =
      (fun pos => if bitmapPre k pos ∈ ext then bitmapWord w₀ k pos else 0) := by
    funext pos; split <;> rename_i hp
    · exact hbm pos hp
    · rfl
  have htk_fn : (fun t => if tickPre k t ∈ ext then tickInfo w₁ k t else ⟨0, 0, 0, 0⟩) =
      (fun t => if tickPre k t ∈ ext then tickInfo w₀ k t else ⟨0, 0, 0, 0⟩) := by
    funext t; split <;> rename_i ht
    · exact htk t ht
    · rfl
  have hv : viewOn ext w₁ k = viewOn ext w₀ k := by
    unfold viewOn
    rw [hsp_v, htk_v, hpf_v, hlf_v, hliq, hfg0, hfg1, hbm_fn, htk_fn]
  refine ⟨hv, ?_⟩
  show Blanc.CL.Model.Store.mk (viewOn ext w₁ k) (poolStoreOn ext w₁ k).positions =
    Blanc.CL.Model.Store.mk (viewOn ext w₀ k) (poolStoreOn ext w₀ k).positions
  rw [hv, hpos_fn]

/-! ### Quiet segments and `c12` `SegmentEffectStatic` / `SegmentRulesAt` -/

/-- Any non-`SSTORE` segment of `PoolManager.initialize` (e.g., before `beforeInitialize` or after
`afterInitialize` to `RETURN`) satisfies `RelOn` and `SegmentEffectStatic` unconditionally. -/
private theorem sload_eq_all_of_lt256 {w₀ w₁ : World}
    (h : ∀ k < 2 ^ 256, sload manager w₁ k = sload manager w₀ k) :
    ∀ k : Nat, sload manager w₁ k = sload manager w₀ k := fun k => by
  have hk := h (k % 2 ^ 256) (Nat.mod_lt _ (by decide))
  have hu : Nat.toU256 (k % 2 ^ 256) = Nat.toU256 k :=
    U256.toNat_inj _ _ (by
      rw [U256.toNat_toU256, U256.toNat_toU256, Nat.lowBits_eq, Nat.lowBits_eq, Nat.mod_mod])
  unfold sload at hk ⊢
  rwa [hu] at hk

private theorem spine_length_drop :
    ∀ (len : Nat) (x : Frame.Run.Node) (j : Nat) (w : Frame.Run.Node),
      (Frame.Run.spine x.run).length ≤ len →
      (Frame.Run.spine x.run)[j]? = some w →
      (Frame.Run.spine w.run).length + j = (Frame.Run.spine x.run).length
  | 0, x, j, w, hl, _ => by
    rw [Nat.le_zero, List.length_eq_zero_iff] at hl
    have hmem := mem_spine_self x
    rw [hl] at hmem; cases hmem
  | len + 1, x, 0, w, _, hw => by
    rw [spine_zero, Option.some.injEq] at hw
    have hweq : w = x := hw.symm
    subst hweq
    omega
  | len + 1, x, j + 1, w, hl, hw => by
    cases hpn : x.parentNext with
    | none =>
      rw [spine_of_parentNext_none hpn, List.getElem?_cons_succ, List.getElem?_nil] at hw
      cases hw
    | some nx =>
      rw [spine_of_parentNext_some hpn, List.getElem?_cons_succ] at hw
      have hlen : (Frame.Run.spine nx.run).length ≤ len := by
        rw [spine_of_parentNext_some hpn, List.length_cons] at hl; omega
      have ih := spine_length_drop len nx j w hlen hw
      rw [spine_of_parentNext_some hpn, List.length_cons]
      omega

private theorem spine_take_mem_ext {F n m ss ssNext : Frame.Run.Node} {S : List Bytes}
    {prev : Option Frame.Run.Node}
    (hstart : SegStartDone F prev n) (hm : m ∈ Frame.Run.spine n.run)
    (_hss_ne : ss ≠ m) (hpn : ss.parentNext = some ssNext) (hm_ssNext : m ∈ Frame.Run.spine ssNext.run)
    (prior : PriorFrameHashes F n S) {j : Nat} (hj : (Frame.Run.spine F.run)[j]? = some ss)
    {z : Bytes} (hz : z ∈ ((Frame.Run.spine F.run).take j).filterMap fun x => hashedAt? (bare x)) :
    z ∈ S ++ segPreN n m := by
  obtain ⟨P, hP⟩ := spine_split_of_mem (segStartDone_mem_spine hstart)
  change Frame.Run.spine F.run = P ++ Frame.Run.spine n.run at hP
  have hj_eq := spine_length_drop _ F j ss (Nat.le_refl _) hj
  have hm_le : (Frame.Run.spine m.run).length ≤ (Frame.Run.spine ssNext.run).length := by
    obtain ⟨Q, hQ⟩ := spine_split_of_mem hm_ssNext
    change Frame.Run.spine ssNext.run = Q ++ Frame.Run.spine m.run at hQ
    rw [hQ, List.length_append]
    exact Nat.le_add_left _ _
  have hlt : (Frame.Run.spine m.run).length < (Frame.Run.spine ss.run).length := by
    rw [spine_of_parentNext_some hpn, List.length_cons]
    omega
  have hm_n_le : (Frame.Run.spine m.run).length ≤ (Frame.Run.spine n.run).length := by
    obtain ⟨Q, hQ⟩ := spine_split_of_mem hm
    change Frame.Run.spine n.run = Q ++ Frame.Run.spine m.run at hQ
    rw [hQ, List.length_append]
    exact Nat.le_add_left _ _
  have hj_bound : j - P.length ≤ (Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1 := by
    have hlenF : (Frame.Run.spine F.run).length = P.length + (Frame.Run.spine n.run).length := by
      rw [hP, List.length_append]
    omega
  obtain ⟨y, hy_take, hy_hash⟩ := List.mem_filterMap.mp hz
  rw [hP, List.take_append, List.mem_append] at hy_take
  rcases hy_take with hy_P | hy_n
  · exact List.mem_append_left _ (prior P hP z
      (List.mem_filterMap.mpr ⟨y, List.mem_of_mem_take hy_P, hy_hash⟩))
  · have hy_seg : y ∈ segNodes n m := by
      unfold segNodes
      rw [← Nat.min_eq_left hj_bound, ← List.take_take] at hy_n
      exact List.mem_of_mem_take hy_n
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨y, hy_seg, hy_hash⟩)

private theorem spine_node_call_charges {F w : Frame.Run.Node} {key : PoolKey}
    (hh : SpineHist (initializeOb key) [] F) (hw : w ∈ Frame.Run.spine F.run) (c : Address) :
    pendingOf c F.start.context (nodeSpawn w) = 0 ∧
      openedAllow c F.start.context (nodeSpawn w) = 0 := by
  cases hs : nodeSpawn w with
  | none => exact ⟨rfl, rfl⟩
  | some sp =>
    obtain ⟨_, _, hat⟩ := hh.mem hw
    have hwc : IsCallNode w = true := by
      cases ht : w.head <;>
        simp only [IsCallNode, nodeSpawn, spawnOf, bare, ht, Frame.Run.Head.spawned?, Option.isSome_some] at hs ⊢
      all_goals cases hs
    rcases hat.2.2.1 hwc with ⟨_, sp', hns, hval, hsel⟩ | ⟨_, sp', hns, hval, hsel⟩
    · obtain rfl := Option.some.inj (hns.symm.trans hs)
      exact ⟨init_call_pending_zero F.start.context sp' c (Or.inl hsel),
        init_call_openedAllow_zero F.start.context sp' c hval (Or.inl hsel)⟩
    · obtain rfl := Option.some.inj (hns.symm.trans hs)
      exact ⟨init_call_pending_zero F.start.context sp' c (Or.inr hsel),
        init_call_openedAllow_zero F.start.context sp' c hval (Or.inr hsel)⟩

private theorem init_end_call_charges {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {key : PoolKey} (hh : SpineHist (initializeOb key) [] F)
    (hstart : SegStartDone F prev n) (hend : SegEndN n m) :
    (∀ c, 0 ≤ pendingOf c F.start.context (startSpawnN prev)) ∧
      (∀ c, pendingOf c F.start.context (nodeSpawn m) = 0) ∧
      (∀ c, openedAllow c F.start.context (nodeSpawn m) = 0) := by
  obtain ⟨Pn, hPn⟩ := spine_split_of_mem (segStartDone_mem_spine hstart)
  have hm_F : m ∈ Frame.Run.spine F.run := by
    change Frame.Run.spine F.run = Pn ++ Frame.Run.spine n.run at hPn
    rw [hPn]
    exact List.mem_append_right _ hend.1
  refine ⟨?_, fun c => (spine_node_call_charges hh hm_F c).1,
    fun c => (spine_node_call_charges hh hm_F c).2⟩
  intro c
  cases hp : prev with
  | none => exact le_refl 0
  | some pc =>
    have hc_mem : pc ∈ Frame.Run.spine F.run := (hp ▸ hstart).prev_mem
    change 0 ≤ pendingOf c F.start.context (nodeSpawn pc)
    rw [(spine_node_call_charges hh hc_mem c).1]

private theorem spine_noTStore {F x : Frame.Run.Node} {key : PoolKey}
    (hh : SpineHist (initializeOb key) [] F) (hx : x ∈ Frame.Run.spine F.run) :
    ¬ IsTStoreNode x := fun ht => by
  obtain ⟨_, _, hat⟩ := hh.mem hx
  exact hat.2.1 ht

private theorem seg_transient_eq {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {key : PoolKey} (hh : SpineHist (initializeOb key) [] F)
    (hstart : SegStartDone F prev n) (hend : SegEndN n m) :
    (nodeWorldN m).transientStorage = (nodeWorldN n).transientStorage := by
  obtain ⟨Pn, hPn⟩ := spine_split_of_mem (segStartDone_mem_spine hstart)
  refine segment_transient_eq_aux _ n m (Nat.le_refl _) hend.1
    (fun x hx hne => segEndN_isRanCall_false hend hx hne) (fun x hx _ => by
      have hx_n := (segNodes_mem_pair _ n m (Nat.le_refl _) hend.1 x hx).1
      have hx_F : x ∈ Frame.Run.spine F.run := by
        change Frame.Run.spine F.run = Pn ++ Frame.Run.spine n.run at hPn
        rw [hPn]
        exact List.mem_append_right _ hx_n
      exact spine_noTStore hh hx_F)

private theorem quiet_segment_effect_of_noSStore {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {G : Ghost} {key : PoolKey}
    (hh : SpineHist (initializeOb key) [] F)
    (hstart : SegStartDone F prev n) (hend : SegEndN n m)
    (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G)
    (noSStore : ∀ w ∈ segNodes n m, w ≠ m → ¬ IsSStoreNode w) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' := by
  have htr : (nodeWorldN m).transientStorage = (nodeWorldN n).transientStorage :=
    seg_transient_eq hh hstart hend
  have hwords : WordsEq (nodeWorldN n) (nodeWorldN m) :=
    ⟨sload_eq_all_of_lt256 fun k hk => segment_sload_eq_of_sstore_ne hend hk code
      (fun w hw hne hss => (noSStore w hw hne hss).elim),
      fun k => by unfold tload; rw [htr]⟩
  obtain ⟨hinc, hpend, hallow⟩ := init_end_call_charges hh hstart hend
  exact quiet_segment_effect hwords hinc hpend hallow fresh parse related

/-- Any non-`SSTORE` segment of `PoolManager.initialize` (e.g., before `beforeInitialize` or after
`afterInitialize` to `RETURN`) satisfies `RelOn` and `SegmentEffectStatic` unconditionally. -/
theorem initialize_quiet_segmentRules {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {G : Ghost}
    (selector : managerSelectorWord F.start.context = Nat.toU256 0x6276cbbe)
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (start : SegStartDone F prev n) (finish : SegEndN n m)
    (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G)
    (noSStore : ∀ w ∈ segNodes n m, w ≠ m → ¬ IsSStoreNode w) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' := by
  obtain ⟨out, st, raw⟩ := rawFinished_form finished
  have hh := initialize_spineHist frame.code frame.entered (beq_iff_eq.mp frame.runsAs)
    frame.noStateGas raw trivial (calldataSelector_initialize selector)
  exact quiet_segment_effect_of_noSStore hh start finish code fresh parse related noSStore

private theorem bitmapWord_zero_of_ticks_zero {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    (ht : ∀ t, (s.ticks t).gross = 0) (pos : Int) : s.bitmapWord pos = 0 := by
  unfold Blanc.CL.Model.Pool.bitmapWord
  have hgen : ∀ (l : List Nat),
      l.foldl (fun (acc b : Nat) =>
        if 0 < (s.ticks ((pos * 256 + (b : Int)) * s.tickSpacing)).gross then acc + 2 ^ b else acc)
        0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      rw [List.foldl_cons, ite_eq_right (by rw [ht]; omega)]
      exact ih
  exact hgen _

private theorem relOn_pool_potential_zero_of_sqrt0 {ext : List Bytes} {w : World} {G : Ghost}
    {key : PoolKey} (hk : key ∈ poolKeysOf ext) (hrel : RelOn ext w G)
    (hsq : sqrtPrice w key = 0) :
    PoolUninit (viewOn ext w key) (poolStoreOn ext w key).positions ∧
      ∀ i : Fin 2, (G key).potential i = 0 := by
  have hk_base := (mem_poolKeysOf_iff.mp hk).2
  have hsq_view : (viewOn ext w key).sqrtPrice = 0 := by
    show (if poolPre key ∈ ext then sqrtPrice w key else 0) = 0
    rw [ite_eq_left hk_base, hsq]
  rcases hrel key hk with ⟨hinv, href, -⟩ | hun
  · exfalso
    have hsp := href.sqrtPrice
    dsimp only [poolStoreOn] at hsp
    rw [hsq_view] at hsp
    have hpr := hinv.1.price.1
    have hm : 0 < Blanc.CL.TickMath.minSqrtPrice := by decide
    omega
  · exact hun

private theorem sstore_world_delta_and_uninit {S : List Bytes} {F : Frame.Run.Node}
    {prev : Option Frame.Run.Node} {n m ss ssNext : Frame.Run.Node}
    {key : PoolKey} {G : Ghost}
    (hh : SpineHist (initializeOb key) [] F) (hrec : F.start.context.recipient = manager)
    (hstart : SegStartDone F prev n) (hend : SegEndN n m)
    (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (hss_mem : ss ∈ segNodes n m) (hss_ne : ss ≠ m) (hss : IsSStoreNode ss)
    (hpn : ss.parentNext = some ssNext) (hm_ssNext : m ∈ Frame.Run.spine ssNext.run)
    (hsplit : segNodes n m = segNodes n ss ++ segNodes ssNext m)
    (hfirst : ∀ w ∈ segNodes n ss, w ≠ ss → ¬ IsSStoreNode w)
    (hno_after : ∀ w ∈ segNodes ssNext m, w ≠ m → ¬ IsSStoreNode w)
    (hkey : SStoreKey ss = Nat.toU256 (poolBase key))
    (hsqrt0 : sqrtPrice ss.start.state.world key = 0)
    (related : RelOn S (nodeWorldN n) G) :
    (∀ k < 2 ^ 256, k ≠ poolBase key →
      sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k) ∧
    (nodeWorldN m).transientStorage = (nodeWorldN n).transientStorage ∧
    sload manager (nodeWorldN m) (poolBase key) = (SStoreVal ss).toNat ∧
    sqrtPrice (nodeWorldN n) key = 0 ∧
    (∀ i : Fin 2, (extendGhost S G key).potential i = 0) := by
  have htr : (nodeWorldN m).transientStorage = (nodeWorldN n).transientStorage :=
    seg_transient_eq hh hstart hend
  have hss_sp := segNodes_mem_pair _ n m (Nat.le_refl _) hend.1 ss hss_mem
  have hnr_pre : ∀ x ∈ segNodes n ss, x ≠ ss → IsRanCall x = false := fun x hx hne => by
    obtain ⟨hx_m, hx_ne_m⟩ := segNodes_prefix_ne hend.1 hss_mem hss_ne hx
    exact segEndN_isRanCall_false hend hx_m hx_ne_m
  have hnr_post : ∀ x ∈ segNodes ssNext m, x ≠ m → IsRanCall x = false := fun x hx hne =>
    segEndN_isRanCall_false hend (by rw [hsplit]; exact List.mem_append_right _ hx) hne
  have hpre_base := segPrefix_sload_eq _ n ss (k := Nat.toU256 (poolBase key))
    (Nat.le_refl _) hss_sp.1 code hnr_pre hfirst
  have hss_rec : ss.start.context.recipient = manager := by
    obtain ⟨Pn, hPn⟩ := spine_split_of_mem (segStartDone_mem_spine hstart)
    have hss_F : ss ∈ Frame.Run.spine F.run := by
      change Frame.Run.spine F.run = Pn ++ Frame.Run.spine n.run at hPn
      rw [hPn]
      exact List.mem_append_right _ hss_sp.1
    exact (congrArg CallContext.recipient (spine_context_eq hss_F)).trans hrec
  obtain ⟨hpost_eq, hpost_ne, hssNext_code⟩ :=
    sstoreNode_post_world hss hpn hss_rec hpre_base.2
  have hpost_base := (segPrefix_sload_eq _ ssNext m (k := Nat.toU256 (poolBase key))
    (Nat.le_refl _) hm_ssNext hssNext_code hnr_post hno_after).1
  have hsl_base_m : sload manager (nodeWorldN m) (poolBase key) = (SStoreVal ss).toNat := by
    unfold sload nodeWorldN
    rw [hpost_base, ← hkey, hpost_eq]
  have hsl_base_n : sload manager (nodeWorldN n) (poolBase key) =
      sload manager ss.start.state.world (poolBase key) := by
    unfold sload nodeWorldN
    rw [← hpre_base.1]
  have hsqrt0_n : sqrtPrice (nodeWorldN n) key = 0 := by
    unfold sqrtPrice slot0
    rw [hsl_base_n]
    exact hsqrt0
  have hother : ∀ k < 2 ^ 256, k ≠ poolBase key →
      sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k := fun k hk hne => by
    have hpre_k := (segPrefix_sload_eq _ n ss (k := Nat.toU256 k)
      (Nat.le_refl _) hss_sp.1 code hnr_pre hfirst).1
    have hpost_k := (segPrefix_sload_eq _ ssNext m (k := Nat.toU256 k)
      (Nat.le_refl _) hm_ssNext hssNext_code hnr_post hno_after).1
    have hkne : Nat.toU256 k ≠ SStoreKey ss := by
      rw [hkey]
      intro heq
      have h' := congrArg U256.toNat heq
      have hpb : poolBase key < 2 ^ 256 := Nat.mod_lt _ (Nat.two_pow_pos 256)
      rw [U256.toNat_toU256_of_lt hk, U256.toNat_toU256_of_lt hpb] at h'
      exact hne h'
    unfold sload nodeWorldN
    rw [hpost_k, hpost_ne _ hkne, hpre_k]
  have hpot0 : ∀ i : Fin 2, (extendGhost S G key).potential i = 0 := fun i => by
    unfold extendGhost
    by_cases hk : key ∈ poolKeysOf S
    · rw [ite_eq_left hk]
      exact (relOn_pool_potential_zero_of_sqrt0 hk related hsqrt0_n).2 i
    · rw [ite_eq_right hk]
      exact emptyGhost_potential key i
  exact ⟨hother, htr, hsl_base_m, hsqrt0_n, hpot0⟩

private theorem initPool_of_slot0Initialized {w : World} {key : PoolKey} {val : U256}
    (hsload : sload manager w (poolBase key) = val.toNat)
    (hslot : Slot0Initialized key.fee.toNat key.tickSpacing.val val) :
    ∃ pool : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW,
      Blanc.CL.Model.initPool key.fee.toNat key.tickSpacing.val (sqrtPrice w key) = some pool ∧
      Blanc.CL.Model.Inv pool ∧
      (∀ i : Fin 2, pool.potential i = 0) ∧
      sqrtPrice w key = pool.sqrtPrice ∧
      Blanc.V4.tick w key = pool.tick ∧
      protocolFee w key = pool.protocolFee ∧
      lpFee w key = pool.lpFee ∧
      key.tickSpacing.val = pool.tickSpacing ∧
      pool.liquidity = 0 ∧
      pool.global0 = 0 ∧
      pool.global1 = 0 ∧
      pool.ticks = (fun _ => default) ∧
      pool.pos = (fun _ => default) := by
  obtain ⟨pool, hinit, hsp, htk, hpf, _, hlp⟩ := slot0Initialized_pool_fields hsload hslot
  obtain ⟨hwf, hfv⟩ := Blanc.CL.Model.initPool_wellFormed hinit
  have hfields : key.tickSpacing.val = pool.tickSpacing ∧ pool.liquidity = 0 ∧
      pool.global0 = 0 ∧ pool.global1 = 0 ∧ pool.ticks = (fun _ => default) ∧
      pool.pos = (fun _ => default) := by
    have hi := hinit
    unfold Blanc.CL.Model.initPool at hi
    split at hi
    · cases hi
    dsimp only at hi
    split at hi
    · rw [Option.some.injEq] at hi
      subst hi
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hi
  exact ⟨pool, hinit, ⟨hwf, hfv⟩, fun i => Blanc.CL.Model.initPool_potential hinit i,
    hsp, htk, hpf, hlp, hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1,
    hfields.2.2.2.2.1, hfields.2.2.2.2.2⟩

private theorem hashSlot_ne_poolBase_of_ne {ext : List Bytes} (apart : PreApart (ext ++ constantPres))
    {x : Bytes} (hx : x ∈ ext) {j : Nat} (hj : j < 8) {key : PoolKey}
    (hkey : poolPre key ∈ ext) (hne : x ≠ poolPre key) :
    hashSlot x j ≠ poolBase key := fun he => by
  rw [poolBase] at he
  have hj' : j ∈ slotOffsets := List.mem_append_left _ (List.mem_range.mpr hj)
  have h0' : 0 ∈ slotOffsets := List.mem_append_left _ (List.mem_range.mpr (by decide))
  exact hne (apart.1 x (List.mem_append_left _ hx) (poolPre key)
    (List.mem_append_left _ hkey) j hj' 0 h0' he).1

private theorem book_update_initPool {S new : List Bytes} {n m : Frame.Run.Node}
    {key : PoolKey} {G : Ghost} {pool : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    (apart : PreApart (S ++ new ++ constantPres))
    (hkey_base : poolPre key ∈ S ++ new)
    (hother : ∀ k < 2 ^ 256, k ≠ poolBase key →
      sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k)
    (htr : (nodeWorldN m).transientStorage = (nodeWorldN n).transientStorage)
    (fresh : FreshZero S new (nodeWorldN n))
    (parse : ParseZero S (S ++ new) (nodeWorldN n))
    (hpot_ext : ∀ i : Fin 2, (extendGhost S G key).potential i = 0)
    (hpot_pool : ∀ i : Fin 2, pool.potential i = 0) (c : Address) :
    book (S ++ new) (nodeWorldN m) (Function.update (extendGhost S G) key pool) c =
      book S (nodeWorldN n) G c := by
  let ext := S ++ new
  have hf : FreshIn S ext (nodeWorldN n) := fun x hx hS =>
    fresh x ((List.mem_append.mp hx).resolve_left hS) hS
  have hsub : ∀ x ∈ S, x ∈ ext := fun _ hx => List.mem_append_left _ hx
  have hj_lt : ∀ x j, hashSlot x j < 2 ^ 256 := fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos 256)
  have h1 : ((claimHoldersOf ext).map fun h =>
      if claimOuterPre h c ∈ ext then (claimBalance (nodeWorldN m) c h : ℚ) else 0).sum =
      ((claimHoldersOf ext).map fun h =>
      if claimOuterPre h c ∈ ext then (claimBalance (nodeWorldN n) c h : ℚ) else 0).sum := by
    refine congrArg List.sum (List.map_congr_left fun h hh => ?_)
    split <;> rename_i ho
    · have hne := (poolPre_ne_claimOuterPre apart key hh c).symm
      have hsl := hother _ (hj_lt _ 0) (hashSlot_ne_poolBase_of_ne apart ho (by decide) hkey_base hne)
      unfold claimBalance
      rw [hsl]
    · rfl
  have h2 : (if feesPre c ∈ ext then (protocolFeesAccrued (nodeWorldN m) c : ℚ) else 0) =
      (if feesPre c ∈ ext then (protocolFeesAccrued (nodeWorldN n) c : ℚ) else 0) := by
    split <;> rename_i hfe
    · have hsl := hother _ (hj_lt _ 0)
        (hashSlot_ne_poolBase_of_ne apart hfe (by decide) hkey_base (poolPre_ne_feesPre key c).symm)
      unfold protocolFeesAccrued
      rw [hsl]
    · rfl
  have h3 : ((poolKeysOf ext).map fun k => match k.side c with
      | some i => (Function.update (extendGhost S G) key pool k).potential i
      | none => 0).sum =
      ((poolKeysOf ext).map fun k => match k.side c with
      | some i => (extendGhost S G k).potential i
      | none => 0).sum := by
    refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
    by_cases hk : k = key
    · subst hk
      rw [Function.update_self]
      cases k.side c with
      | none => rfl
      | some i => simp only [hpot_pool i, hpot_ext i]
    · rw [Function.update_of_ne hk]
  have h4 : ((deltaAccountsOf ext c).map fun a => (delta (nodeWorldN m) a c : ℚ)).sum =
      ((deltaAccountsOf ext c).map fun a => (delta (nodeWorldN n) a c : ℚ)).sum := by
    refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
    unfold delta tload
    rw [htr]
  have heq : book ext (nodeWorldN m) (Function.update (extendGhost S G) key pool) c =
      book ext (nodeWorldN n) (extendGhost S G) c := by
    unfold book
    exact congr (congrArg (· + ·)
      (congr (congrArg (· + ·) (congr (congrArg (· + ·) h1) h2)) h3)) h4
  exact heq.trans (book_extend G hsub hf parse c)

private theorem relOn_update_initPool {S new : List Bytes} {n m : Frame.Run.Node}
    {key : PoolKey} {G : Ghost} {pool : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    (apart : PreApart (S ++ new ++ constantPres))
    (hkey_id_ext : key.idPre ∈ S ++ new) (hkey_base_ext : poolPre key ∈ S ++ new)
    (hother : ∀ k < 2 ^ 256, k ≠ poolBase key →
      sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k)
    (fresh : FreshZero S new (nodeWorldN n))
    (parse : ParseZero S (S ++ new) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G)
    (hsqrt0_n : sqrtPrice (nodeWorldN n) key = 0)
    (hpool_inv : Blanc.CL.Model.Inv pool)
    (hsp_m : sqrtPrice (nodeWorldN m) key = pool.sqrtPrice)
    (htk_m : Blanc.V4.tick (nodeWorldN m) key = pool.tick)
    (hpf_m : protocolFee (nodeWorldN m) key = pool.protocolFee)
    (hlp_m : lpFee (nodeWorldN m) key = pool.lpFee)
    (hts_m : key.tickSpacing.val = pool.tickSpacing)
    (hpl_liq : pool.liquidity = 0) (hpl_g0 : pool.global0 = 0) (hpl_g1 : pool.global1 = 0)
    (hpl_ticks : pool.ticks = fun _ => default) (hpl_pos : pool.pos = fun _ => default)
    (hord : key.currency0.toU256.toNat < key.currency1.toU256.toNat) :
    RelOn (S ++ new) (nodeWorldN m) (Function.update (extendGhost S G) key pool) := by
  let ext := S ++ new
  have hsub : ∀ x ∈ S, x ∈ ext := fun _ hx => List.mem_append_left _ hx
  have hf : FreshIn S ext (nodeWorldN n) := fun x hx hS =>
    fresh x ((List.mem_append.mp hx).resolve_left hS) hS
  have hrel_n : RelOn ext (nodeWorldN n) (extendGhost S G) := relOn_extend hsub hf parse related
  have hj_lt : ∀ x j, hashSlot x j < 2 ^ 256 := fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos 256)
  intro k hk
  by_cases hkeq : k = key
  · subst hkeq
    rw [Function.update_self]
    refine Or.inl ⟨hpool_inv, ?_, hord⟩
    have hun := (relOn_pool_potential_zero_of_sqrt0
      (mem_poolKeysOf_iff.mpr ⟨hkey_id_ext, hkey_base_ext⟩) hrel_n hsqrt0_n).1
    have hliq_clean : Blanc.V4.liquidity (nodeWorldN n) k = 0 := by
      have h := hun.liquidity
      change (if poolPre k ∈ ext then Blanc.V4.liquidity (nodeWorldN n) k else 0) = 0 at h
      rwa [ite_eq_left hkey_base_ext] at h
    have hfg_clean : ∀ i : Fin 2, feeGrowthGlobal (nodeWorldN n) k i = 0 := by
      have h0 := hun.global0
      have h1 := hun.global1
      change (if poolPre k ∈ ext then feeGrowthGlobal (nodeWorldN n) k 0 else 0) = 0 at h0
      change (if poolPre k ∈ ext then feeGrowthGlobal (nodeWorldN n) k 1 else 0) = 0 at h1
      rw [ite_eq_left hkey_base_ext] at h0 h1
      intro i
      match i with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact h1
      | ⟨n + 2, hi⟩ => exact absurd hi (by omega)
    have hbm_clean : ∀ pos : Int, bitmapPre k pos ∈ ext → bitmapWord (nodeWorldN n) k pos = 0 :=
      fun pos hb => by
        have h := hun.bitmap pos
        change (if bitmapPre k pos ∈ ext then bitmapWord (nodeWorldN n) k pos else 0) = 0 at h
        rwa [ite_eq_left hb] at h
    have hliq_m : Blanc.V4.liquidity (nodeWorldN m) k = 0 := by
      have hne : hashSlot (poolPre k) 3 ≠ poolBase k := fun he => by
        rw [poolBase] at he
        have := apart.1 (poolPre k) (List.mem_append_left _ hkey_base_ext)
          (poolPre k) (List.mem_append_left _ hkey_base_ext)
          3 (List.mem_append_left _ (List.mem_range.mpr (by decide)))
          0 (List.mem_append_left _ (List.mem_range.mpr (by decide))) he
        exact (by decide : (3 : Nat) ≠ 0) this.2
      unfold Blanc.V4.liquidity
      rw [poolBase_add, hother _ (hj_lt _ 3) hne, ← poolBase_add]
      exact hliq_clean
    have hfg_m : ∀ i : Fin 2, feeGrowthGlobal (nodeWorldN m) k i = 0 := fun i => by
      match i with
      | ⟨0, _⟩ =>
        have hne : hashSlot (poolPre k) 1 ≠ poolBase k := fun he => by
          rw [poolBase] at he
          have := apart.1 (poolPre k) (List.mem_append_left _ hkey_base_ext)
            (poolPre k) (List.mem_append_left _ hkey_base_ext)
            1 (List.mem_append_left _ (List.mem_range.mpr (by decide)))
            0 (List.mem_append_left _ (List.mem_range.mpr (by decide))) he
          exact (by decide : (1 : Nat) ≠ 0) this.2
        unfold feeGrowthGlobal
        rw [Nat.add_zero, poolBase_add, hother _ (hj_lt _ 1) hne, ← poolBase_add]
        have h0 := hfg_clean 0
        unfold feeGrowthGlobal at h0
        rwa [Nat.add_zero] at h0
      | ⟨1, _⟩ =>
        have hne : hashSlot (poolPre k) 2 ≠ poolBase k := fun he => by
          rw [poolBase] at he
          have := apart.1 (poolPre k) (List.mem_append_left _ hkey_base_ext)
            (poolPre k) (List.mem_append_left _ hkey_base_ext)
            2 (List.mem_append_left _ (List.mem_range.mpr (by decide)))
            0 (List.mem_append_left _ (List.mem_range.mpr (by decide))) he
          exact (by decide : (2 : Nat) ≠ 0) this.2
        unfold feeGrowthGlobal
        change sload manager (nodeWorldN m) ((poolBase k + 2) % 2 ^ 256) = 0
        rw [poolBase_add, hother _ (hj_lt _ 2) hne, ← poolBase_add]
        have h1 := hfg_clean 1
        unfold feeGrowthGlobal at h1
        change sload manager (nodeWorldN n) ((poolBase k + 2) % 2 ^ 256) = 0 at h1
        exact h1
      | ⟨n + 2, hi⟩ => exact absurd hi (by omega)
    have hticks_m : ∀ t : Int, ((viewOn ext (nodeWorldN m) k).ticks t) = ⟨0, 0, 0, 0⟩ := fun t => by
      unfold viewOn
      dsimp only
      split <;> rename_i ht_ext
      · have hne_t := (poolPre_ne_tickPre apart k k hkey_base_ext t).symm
        have h0 := hother _ (hj_lt _ 0) (hashSlot_ne_poolBase_of_ne apart ht_ext (by decide) hkey_base_ext hne_t)
        have h1 := hother _ (hj_lt _ 1) (hashSlot_ne_poolBase_of_ne apart ht_ext (by decide) hkey_base_ext hne_t)
        have h2 := hother _ (hj_lt _ 2) (hashSlot_ne_poolBase_of_ne apart ht_ext (by decide) hkey_base_ext hne_t)
        have heq_t : tickInfo (nodeWorldN m) k t = tickInfo (nodeWorldN n) k t := by
          unfold tickInfo; rw [h0, h1, h2]
        rw [heq_t]
        have h := hun.ticks t
        change (if tickPre k t ∈ ext then tickInfo (nodeWorldN n) k t else ⟨0, 0, 0, 0⟩) =
          ⟨0, 0, 0, 0⟩ at h
        rwa [ite_eq_left ht_ext] at h
      · rfl
    have hbm_m : ∀ pos : Int, (viewOn ext (nodeWorldN m) k).bitmap pos = 0 := fun pos => by
      unfold viewOn
      dsimp only
      split <;> rename_i hb_ext
      · have hne_b := (poolPre_ne_bitmapPre apart k k hkey_base_ext pos).symm
        have h0 := hother _ (hj_lt _ 0) (hashSlot_ne_poolBase_of_ne apart hb_ext (by decide) hkey_base_ext hne_b)
        unfold bitmapWord
        rw [h0]
        exact hbm_clean pos hb_ext
      · rfl
    have hpos_m : ∀ q : Blanc.CL.Model.V4KeyW,
        ((poolStoreOn ext (nodeWorldN m) k).positions q) = ⟨0, 0, 0⟩ := fun q => by
      unfold poolStoreOn
      dsimp only
      split <;> rename_i hq_ext
      · have hne_q := (poolPre_ne_positionPre apart k k hkey_base_ext q).symm
        have h0 := hother _ (hj_lt _ 0) (hashSlot_ne_poolBase_of_ne apart hq_ext.1 (by decide) hkey_base_ext hne_q)
        have h1 := hother _ (hj_lt _ 1) (hashSlot_ne_poolBase_of_ne apart hq_ext.1 (by decide) hkey_base_ext hne_q)
        have h2 := hother _ (hj_lt _ 2) (hashSlot_ne_poolBase_of_ne apart hq_ext.1 (by decide) hkey_base_ext hne_q)
        have hpeq : positionLiquidity (nodeWorldN m) (posOf k q) =
            positionLiquidity (nodeWorldN n) (posOf k q) ∧
            positionLast (nodeWorldN m) (posOf k q) 0 =
              positionLast (nodeWorldN n) (posOf k q) 0 ∧
            positionLast (nodeWorldN m) (posOf k q) 1 =
              positionLast (nodeWorldN n) (posOf k q) 1 := by
          unfold positionLiquidity positionLast
          change bits (sload manager (nodeWorldN m) (hashSlot (positionPre (posOf k q)) 0)) 0 128 =
              bits (sload manager (nodeWorldN n) (hashSlot (positionPre (posOf k q)) 0)) 0 128 ∧
            sload manager (nodeWorldN m) (hashSlot (positionPre (posOf k q)) 1) =
              sload manager (nodeWorldN n) (hashSlot (positionPre (posOf k q)) 1) ∧
            sload manager (nodeWorldN m) (hashSlot (positionPre (posOf k q)) 2) =
              sload manager (nodeWorldN n) (hashSlot (positionPre (posOf k q)) 2)
          rw [h0, h1, h2]; exact ⟨rfl, rfl, rfl⟩
        have h := hun.positions q
        unfold poolStoreOn at h
        dsimp only at h
        rw [ite_eq_left hq_ext] at h
        rw [hpeq.1, hpeq.2.1, hpeq.2.2]
        exact h
      · rfl
    refine
      { sqrtPrice := by
          show (if poolPre k ∈ ext then sqrtPrice (nodeWorldN m) k else 0) = pool.sqrtPrice
          rw [ite_eq_left hkey_base_ext]; exact hsp_m
        tick := by
          show (if poolPre k ∈ ext then Blanc.V4.tick (nodeWorldN m) k else 0) = pool.tick
          rw [ite_eq_left hkey_base_ext]; exact htk_m
        protocolFee := by
          show (if poolPre k ∈ ext then protocolFee (nodeWorldN m) k else 0) = pool.protocolFee
          rw [ite_eq_left hkey_base_ext]; exact hpf_m
        lpFee := by
          show (if poolPre k ∈ ext then lpFee (nodeWorldN m) k else 0) = pool.lpFee
          rw [ite_eq_left hkey_base_ext]; exact hlp_m
        tickSpacing := by
          show (viewOn ext (nodeWorldN m) k).tickSpacing = pool.tickSpacing
          exact hts_m
        liquidity := by
          show (if poolPre k ∈ ext then Blanc.V4.liquidity (nodeWorldN m) k else 0) = pool.liquidity
          rw [ite_eq_left hkey_base_ext, hliq_m, hpl_liq]
        global := fun i => by
          match i with
          | ⟨0, _⟩ =>
            show ((if poolPre k ∈ ext then feeGrowthGlobal (nodeWorldN m) k 0 else 0 : Nat) : Int) =
              pool.global0 % 2 ^ 256
            rw [ite_eq_left hkey_base_ext, hfg_m 0, hpl_g0]; rfl
          | ⟨1, _⟩ =>
            show ((if poolPre k ∈ ext then feeGrowthGlobal (nodeWorldN m) k 1 else 0 : Nat) : Int) =
              pool.global1 % 2 ^ 256
            rw [ite_eq_left hkey_base_ext, hfg_m 1, hpl_g1]; rfl
          | ⟨n + 2, hi⟩ => exact absurd hi (by omega)
        gross := fun t _ => by
          show ((viewOn ext (nodeWorldN m) k).ticks t).liquidityGross = (pool.ticks t).gross
          rw [hticks_m t, hpl_ticks]; rfl
        net := fun t _ => by
          show ((viewOn ext (nodeWorldN m) k).ticks t).liquidityNet = (pool.ticks t).net
          rw [hticks_m t, hpl_ticks]; rfl
        outside := fun t _ i => by
          show (((viewOn ext (nodeWorldN m) k).ticks t).outside i : Int) = (pool.ticks t).out i % 2 ^ 256
          rw [hticks_m t, hpl_ticks]
          match i with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => rfl
          | ⟨n + 2, hi⟩ => exact absurd hi (by omega)
        bitmap := fun w _ => by
          show (viewOn ext (nodeWorldN m) k).bitmap w = pool.bitmapWord w
          rw [hbm_m w, bitmapWord_zero_of_ticks_zero (fun t => by rw [hpl_ticks]; rfl) w]
        posLiquidity := fun q => by
          show ((poolStoreOn ext (nodeWorldN m) k).positions q).liquidity = (pool.pos q).liquidity
          rw [hpos_m q, hpl_pos]; rfl
        posLast := fun q i => by
          show (((poolStoreOn ext (nodeWorldN m) k).positions q).last i : Int) = (pool.pos q).last i % 2 ^ 256
          rw [hpos_m q, hpl_pos]
          match i with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => rfl
          | ⟨n + 2, hi⟩ => exact absurd hi (by omega) }
  · rw [Function.update_of_ne hkeq]
    obtain ⟨hv, hp⟩ := viewOn_poolStoreOn_other_pool apart hk hkey_id_ext hkey_base_ext hkeq hother
    have hr := hrel_n k hk
    rw [← hv, ← hp] at hr
    exact hr

private theorem segmentEffect_update_initPool {S : List Bytes} {F : Frame.Run.Node}
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    {key : PoolKey} {G : Ghost} {pool : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    (hh : SpineHist (initializeOb key) [] F)
    (hstart : SegStartDone F prev n) (hend : SegEndN n m)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (hkey_id : key.idPre ∈ S ++ segPreN n m) (hkey_base : poolPre key ∈ S ++ segPreN n m)
    (hother : ∀ k < 2 ^ 256, k ≠ poolBase key →
      sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k)
    (htr : (nodeWorldN m).transientStorage = (nodeWorldN n).transientStorage)
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (hpot_ext : ∀ i : Fin 2, (extendGhost S G key).potential i = 0)
    (hpot_pool : ∀ i : Fin 2, pool.potential i = 0)
    (hsqrt0 : sqrtPrice (nodeWorldN n) key = 0) :
    SegmentEffectStatic F S prev n m G (Function.update (extendGhost S G) key pool) := by
  have hf : FreshIn S (S ++ segPreN n m) (nodeWorldN n) := fun x hx hS =>
    fresh x ((List.mem_append.mp hx).resolve_left hS) hS
  have hseen : nonzeroDeltas (S ++ segPreN n m) (nodeWorldN m) =
      nonzeroDeltas (S ++ segPreN n m) (nodeWorldN n) := by
    unfold nonzeroDeltas
    have hte : ∀ k, tload manager (nodeWorldN m) k = tload manager (nodeWorldN n) k := fun k => by
      unfold tload; rw [htr]
    simp only [hte]
  have hcount := hseen.trans (nonzeroDeltas_extend (fun _ hx => List.mem_append_left _ hx) hf)
  have htr_eq : ∀ k, tload manager (nodeWorldN m) k = tload manager (nodeWorldN n) k := fun k => by
    unfold tload; rw [htr]
  have hsynced : syncedCurrency (nodeWorldN m) = syncedCurrency (nodeWorldN n) :=
    congrArg wordAddr (htr_eq _)
  have hcountEq : deltaCount (nodeWorldN m) = deltaCount (nodeWorldN n) := htr_eq _
  have hlocked : Locked (nodeWorldN m) ↔ Locked (nodeWorldN n) := by
    unfold Locked; rw [htr_eq]
  obtain ⟨hinc, hpend, hallow⟩ := init_end_call_charges hh hstart hend
  have hbook := book_update_initPool apart hkey_base hother htr fresh parse hpot_ext hpot_pool
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    rw [hbook c, hpend c, hallow c]
    have hi : (0 : ℚ) ≤ (pendingOf c F.start.context (startSpawnN prev) : ℚ) := by
      exact_mod_cast hinc c
    have hc : 0 ≤ creditStatic F prev n (nodeWorldN n) (nodeWorldN m) c := by
      unfold creditStatic
      rw [hsynced]
      simp only [and_not_self, and_false, ↓reduceIte, add_zero]
      split
      · exact_mod_cast Nat.zero_le _
      · exact le_refl 0
    simp only [Int.cast_zero, Nat.cast_zero, add_zero]
    rw [add_assoc]
    exact le_add_of_nonneg_right (add_nonneg hi hc)
  · intro c _ hc
    exact Or.inl ⟨hsynced.symm.trans hc, htr_eq _⟩
  · intro _
    exact ⟨fun x _ => htr_eq _, hcountEq⟩
  · intro hu hl
    exact (hu (hlocked.mp hl)).elim
  · intro c h
    exact (h (hpend c)).elim
  · rw [hcountEq, hcount, sub_self, sub_self]
  · intro k hk hna
    refine ⟨hother k hk fun hbase => hna ?_, htr_eq k⟩
    exact Or.inr ⟨poolPre key, List.mem_append_left _ hkey_base, 0,
      List.mem_append_left _ (List.mem_range.mpr (by decide)), by
      rw [hbase, poolBase, hashSlot_zero_eq_keccakN]⟩
  · intro k hk hnso
    exact hother k hk fun hbase => hnso (Or.inr ⟨poolPre key, hkey_base, 0, by decide,
      by rw [hbase, poolBase, hashSlot_zero_eq_keccakN], StorePreOrigin.pool key.idPre hkey_id⟩)
  · intro key' _ hne
    by_cases hb : poolBase key' = poolBase key
    · exact (hne (by unfold sqrtPrice slot0; rw [hb]; exact hsqrt0)).elim
    · unfold sqrtPrice slot0 at hne ⊢
      rwa [hother (poolBase key') (hashSlot_lt _ _) hb]

/-- The segment either makes no persistent write or initialises the witnessed pool's
base word. The other persistent slots and the previous zero price are shared
by the solvency and fee-growth arguments. -/
private theorem initialize_segment_writes {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {G : Ghost}
    (hh : SpineHist (initializeOb (frameKey F)) [] F) (frame : ManagerFrame F)
    (start : SegStartDone F prev n) (finish : SegEndN n m)
    (prior : PriorFrameHashes F n S) (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (related : RelOn S (nodeWorldN n) G) :
    (∀ w ∈ segNodes n m, w ≠ m → ¬ IsSStoreNode w) ∨
    ∃ val : U256, (frameKey F).idPre ∈ S ++ segPreN n m ∧ poolPre (frameKey F) ∈ S ++ segPreN n m ∧
      (∀ slot < 2 ^ 256, slot ≠ poolBase (frameKey F) → sload manager (nodeWorldN m) slot = sload manager (nodeWorldN n) slot) ∧
      (nodeWorldN m).transientStorage = (nodeWorldN n).transientStorage ∧
      sload manager (nodeWorldN m) (poolBase (frameKey F)) = val.toNat ∧ sqrtPrice (nodeWorldN n) (frameKey F) = 0 ∧
      (∀ i, (extendGhost S G (frameKey F)).potential i = 0) ∧
      Slot0Initialized (frameKey F).fee.toNat (frameKey F).tickSpacing.val val ∧
      (frameKey F).currency0.toU256.toNat < (frameKey F).currency1.toU256.toNat := by
  have hrec : F.start.context.recipient = manager := beq_iff_eq.mp frame.runsAs
  rcases init_segment_sstore_cases hh hrec start finish code with hno |
      ⟨ss, ssNext, hss_mem, hss_ne, hss, hpn, hm_ssNext, hsplit, hfirst, hno_after,
        hkey, hsqrt0, hslot, hord⟩
  · exact Or.inl hno
  · have hss_sp := segNodes_mem_pair _ n m (Nat.le_refl _) finish.1 ss hss_mem
    obtain ⟨Pn, hPn⟩ := spine_split_of_mem (segStartDone_mem_spine start)
    have hss_F : ss ∈ Frame.Run.spine F.run := by
      change Frame.Run.spine F.run = Pn ++ Frame.Run.spine n.run at hPn
      rw [hPn]
      exact List.mem_append_right _ hss_sp.1
    obtain ⟨j, hj, observed⟩ := hh.mem hss_F
    have hEq : ((Frame.Run.spine F.run).take j).filterMap (fun x => hashedAt? (bare x)) =
        [ (frameKey F).idPre, poolPre (frameKey F) ] := by
      have h := (observed.1 hss).1
      rw [List.nil_append] at h
      exact h
    have hkey_id_ext : (frameKey F).idPre ∈ S ++ segPreN n m := by
      have hz : (frameKey F).idPre ∈
          ((Frame.Run.spine F.run).take j).filterMap (fun x => hashedAt? (bare x)) := by
        rw [hEq]; exact List.mem_cons_self ..
      exact spine_take_mem_ext start finish.1 hss_ne hpn hm_ssNext prior hj hz
    have hkey_base_ext : poolPre (frameKey F) ∈ S ++ segPreN n m := by
      have hz : poolPre (frameKey F) ∈
          ((Frame.Run.spine F.run).take j).filterMap (fun x => hashedAt? (bare x)) := by
        rw [hEq]; exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
      exact spine_take_mem_ext start finish.1 hss_ne hpn hm_ssNext prior hj hz
    obtain ⟨hother, htr, hsl_base_m, hsqrt0_n, hpot_ext⟩ := sstore_world_delta_and_uninit
      hh hrec start finish code hss_mem hss_ne hss hpn hm_ssNext hsplit hfirst hno_after
      hkey hsqrt0 related
    exact Or.inr ⟨_, hkey_id_ext, hkey_base_ext, hother, htr, hsl_base_m, hsqrt0_n, hpot_ext, hslot, hord⟩

/-- **Segment theorem for `PoolManager.initialize`**: every segment of `initialize` keeps `RelOn`
and does what `SegmentEffectStatic` says. -/
theorem initialize_segmentRules {F : Frame.Run.Node}
    (selector : managerSelectorWord F.start.context = Nat.toU256 0x6276cbbe)
    (S : List Bytes) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node) (G : Ghost)
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (_staticKept : AllStaticProtectedKept F) (_sized : FrameSized F)
    (start : SegStartDone F prev n) (finish : SegEndN n m)
    (prior : PriorFrameHashes F n S) (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' := by
  obtain ⟨out, st, raw⟩ := rawFinished_form finished
  have hh := initialize_spineHist frame.code frame.entered (beq_iff_eq.mp frame.runsAs)
    frame.noStateGas raw trivial (calldataSelector_initialize selector)
  rcases initialize_segment_writes hh frame start finish prior code related with noStore |
      ⟨_, hkey_id_ext, hkey_base_ext, hother, htr, hsl_base_m, hsqrt0_n, hpot_ext, hslot, hord⟩
  · exact quiet_segment_effect_of_noSStore hh start finish code fresh parse related noStore
  · obtain ⟨pool, _, hpool_inv, hpot_pool, hsp_m, htk_m, hpf_m, hlp_m, hts_m,
        hpl_liq, hpl_g0, hpl_g1, hpl_ticks, hpl_pos⟩ :=
      initPool_of_slot0Initialized hsl_base_m hslot
    refine ⟨Function.update (extendGhost S G) (frameKey F) pool, ?_, ?_⟩
    · exact relOn_update_initPool apart hkey_id_ext hkey_base_ext hother fresh parse related
        hsqrt0_n hpool_inv hsp_m htk_m hpf_m hlp_m hts_m hpl_liq hpl_g0 hpl_g1 hpl_ticks hpl_pos hord
    · exact segmentEffect_update_initPool hh start finish apart hkey_id_ext hkey_base_ext
        hother htr fresh parse hpot_ext hpot_pool hsqrt0_n

/-- Every finished `PoolManager.initialize(PoolKey,uint160)` frame (`0x6276cbbe`) satisfies
`SegmentRulesAt F`. -/
theorem segmentRulesAt_initialize {F : Frame.Run.Node}
    (selector : managerSelectorWord F.start.context = Nat.toU256 0x6276cbbe) : SegmentRulesAt F :=
  fun S prev n m G frame finished staticKept sized start finish prior _ _ _ _ code apart fresh parse related =>
    initialize_segmentRules selector S prev n m G frame finished staticKept sized start finish
      prior code apart fresh parse related

/-- Initialising a pool writes only that pool's base word, and the pool had no gross liquidity
before: every segment keeps the fee growth inside every listed range with positive gross
liquidity at its start. -/
theorem growthFrameAt_initialize {F : Frame.Run.Node}
    (selector : managerSelectorWord F.start.context = Nat.toU256 0x6276cbbe) : GrowthFrameAt F := by
  intro S prev n m G frame finished _ _ start finish prior code apart _ related key r side _ hk base lo hi positive
  intro _ _ _
  obtain ⟨prev', start'⟩ := start.exists_done
  obtain ⟨_, _, raw⟩ := rawFinished_form finished
  have hh := initialize_spineHist frame.code frame.entered (beq_iff_eq.mp frame.runsAs)
    frame.noStateGas raw trivial (calldataSelector_initialize selector)
  have baseT : poolPre key ∈ S ++ segPreN n m := List.mem_append_left _ base
  suffices reads : RangeReadsKept (S ++ segPreN n m) (nodeWorldN n) (nodeWorldN m) key from
    reads.growth side (List.mem_append_left _ lo) (List.mem_append_left _ hi)
  rcases initialize_segment_writes hh frame start' finish prior code related with noStore |
      ⟨_, _, baseHash, other, _, _, zeroPrice, _, _, _⟩
  · exact (RangeWordsKept.of_stores finish code fun w hw ne store => (noStore w hw ne store).elim).reads baseT
  · refine .of_pool_record apart baseHash baseT (fun s hs ne => other s hs (ne 0 (by decide))) fun same => ?_
    have zero : sqrtPrice (nodeWorldN n) key = 0 := by
      unfold sqrtPrice slot0 poolBase at zeroPrice ⊢
      rw [same]
      exact zeroPrice
    have empty := (relOn_pool_potential_zero_of_sqrt0 hk related zero).1.ticks r.lo
    rw [viewOn_ticks lo] at empty
    exact absurd positive (Nat.not_lt.mpr (Nat.le_of_eq (congrArg Blanc.CL.TickInfo.liquidityGross empty)))

end Blanc.V4.Proof

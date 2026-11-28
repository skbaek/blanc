import Blanc.Chain.DoneCallFacts
import Blanc.Lift.UniswapV4.PoolManager.SwapStores
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyProvenance
import Blanc.Uniswap.V4.Proof.SolvencyInterface

/-!
# Concrete `swap` persistent store attribution (`StoreOrigin` and `persistentFrame`)

Proves that every `SSTORE` executed on any stopping PoolManager `swap` spine targets a `StoreOrigin`
preimage-traceable slot (including pool `idPre` and `poolPreOfId` ancestors) hashed before that
store, and concludes `SegmentEffectStatic.persistentFrame` for every `swap` segment.

* `segment_sload_eq_of_sstore_ne`: contract-neutral segment `sload` preservation when no `SSTORE`
  on the segment's nodes (prior to the end node) writes slot `k`.
* `swap_spine_storeOrigin`: kernel-checked (`SwapStores.swapAnn_ok` + `swapTail_ok`) spine-wide
  `StoreOrigin` attribution for stopping PoolManager `swap` frames.
* `swap_segment_persistentFrame`: exact `persistentFrame` clause for every `swap` segment `n … m`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.Keys SwapKeys Blanc.Chain

/-! ### Contract-neutral single-step and segment `sload` preservation -/

private theorem plainOp_family_persistent {op : PlainOp} (h : PlainOp.family op = .store .persistent) :
    op = .sstore := by
  cases op <;> simp only [PlainOp.family, reduceCtorEq, Family.store.injEq] at h ⊢

private theorem applyStoreTouch_state_of_transient (rules : ForkRules) (recipient : Address)
    {touch : StoreTouch} {k v : U256} (hw : touch.write = some (.transient k v)) (s : Frame.State) :
    (s.applyStoreTouch rules recipient touch).world.state = s.world.state := by
  unfold Frame.State.applyStoreTouch
  rcases touch with ⟨rs, wk, nr, ra, wr⟩
  dsimp only at hw ⊢
  subst hw
  cases rs <;> cases wk <;> cases nr <;> cases ra <;> rfl

private theorem sloadCodeRel_nonce (a : Address) (k val : U256) (ctx : CallContext) :
    NonceClosed (fun st _ => (st.get a).storage.get k = val ∧ (st.get a).code.size ≠ 0) ctx where
  nonce _ st τ h := by
    by_cases hb : ctx.recipient = a
    · subst hb
      unfold State.incrementNonce
      rw [State.get_writeAccount_erase_self _ _ _ h.2]
      exact h
    · unfold State.incrementNonce
      rw [State.get_writeAccount_ne _ _ hb _]
      exact h

private theorem sstore_world_state (rules : ForkRules) (recipient : Address)
    {touch : StoreTouch} {k v : U256} (hw : touch.write = some (.storage k v)) (s : Frame.State) :
    (s.applyStoreTouch rules recipient touch).world.state =
      s.world.state.setStorageValue recipient k v := by
  unfold Frame.State.applyStoreTouch
  rcases touch with ⟨rs, wk, nr, ra, wr⟩
  dsimp only at hw ⊢
  subst hw
  cases rs <;> cases wk <;> cases nr <;> cases ra <;> rfl

/-- A single non-branching `step` preserves account `a`'s storage slot `k` (assuming `a` holds
nonempty code, and `SSTORE` at `a` does not target slot `k`). -/
theorem step_next_sload_eq_of_ne {r : Frame.Running} {pc' : Nat} {s' : Frame.State}
    {a : Address} {k : U256}
    (hcode : (r.state.world.state.get a).code.size ≠ 0)
    (hs : step r = .ok (.next pc' s'))
    (hne : r.context.code.getOp r.pc = some (.next (.plain .sstore)) →
      r.context.recipient = a → r.state.stack.headD 0 ≠ k) :
    (s'.world.state.get a).storage.get k = (r.state.world.state.get a).storage.get k := by
  by_cases hss : r.getOp = some (.next (.plain .sstore))
  · unfold step at hs
    rw [hss] at hs
    dsimp only at hs
    have hs_next := Except.ok.inj hs
    simp only [NextOp.step] at hs_next
    obtain ⟨hrun, -⟩ := ofHalt_next hs_next
    simp only [PlainOp.run, PlainOp.runCore, PlainOp.family, Family.run,
      Frame.State.liftStore] at hrun
    split at hrun
    · cases hrun
    · rename_i m t ht
      have hst_eq := Except.ok.inj hrun
      subst hst_eq
      obtain ⟨key, val, rest, -, hstk, -, -, -, -, -, -, htw⟩ := SstoreRow.step_ok ht
      rw [sstore_world_state _ _ (by rw [htw])]
      by_cases ha : r.context.recipient = a
      · subst ha
        rw [State.setStorageValue_get_self]
        have hne_key : k ≠ key := Ne.symm (by
          change r.state.machine.stack = key :: val :: rest at hstk
          have hhead := hne hss rfl
          change r.state.machine.stack.headD 0 ≠ k at hhead
          rw [hstk, List.headD_cons] at hhead
          exact hhead)
        dsimp only
        rw [Storage.get_set_ne _ hne_key.symm]
        rfl
      · rw [State.setStorageValue_get_ne _ ha]
        rfl
  · unfold step at hs
    cases hgo : r.getOp with
    | none => rw [hgo] at hs; cases hs
    | some op =>
      rw [hgo] at hs
      cases op with
      | halt l =>
        simp only [Except.map] at hs
        split at hs <;> cases hs
      | jump j =>
        have hj := JumpOp.runCore_wk
          (R := fun st _ => (st.get a).storage.get k = (r.state.world.state.get a).storage.get k)
          r.pc r.context rfl j
        have hs_eq := Except.ok.inj hs
        unfold JumpOp.run at hs_eq
        split at hs_eq
        · cases hs_eq
        · rename_i pc s he
          rw [he] at hj
          cases hs_eq
          exact hj
      | next n =>
        have hs_next := Except.ok.inj hs
        simp only [NextOp.step] at hs_next
        cases n with
        | push xs hb =>
          obtain ⟨hok, -⟩ := ofHalt_next hs_next
          obtain ⟨m, -, rfl⟩ := liftMachine_ok hok
          rfl
        | dupn imm =>
          obtain ⟨hok, -⟩ := ofHalt_next hs_next
          obtain ⟨m, -, rfl⟩ := liftMachine_ok hok
          rfl
        | swapn imm =>
          obtain ⟨hok, -⟩ := ofHalt_next hs_next
          obtain ⟨m, -, rfl⟩ := liftMachine_ok hok
          rfl
        | exchange imm =>
          obtain ⟨hok, -⟩ := ofHalt_next hs_next
          obtain ⟨m, -, rfl⟩ := liftMachine_ok hok
          rfl
        | message m =>
          have hm := MessageOp.step_wkn r.context
            (sloadCodeRel_nonce a k ((r.state.world.state.get a).storage.get k) r.context)
            r.state ⟨rfl, hcode⟩ m
          have hstep := MessageOp.Outcome.toStep_wk (pc := r.pc + (NextOp.message m).size) hm
          dsimp only at hs_next
          rw [hs_next] at hstep
          exact hstep.1
        | plain op =>
          have hop : op ≠ .sstore := fun he => hss (by rw [hgo, he])
          obtain ⟨hok, -⟩ := ofHalt_next hs_next
          simp only [PlainOp.run, PlainOp.runCore] at hok
          cases hfam : PlainOp.family op with
          | word row =>
            rw [hfam] at hok; obtain ⟨m, -, rfl⟩ := liftMachine_ok hok; rfl
          | shuffle row =>
            rw [hfam] at hok; obtain ⟨m, -, rfl⟩ := liftMachine_ok hok; rfl
          | memory row =>
            rw [hfam] at hok; obtain ⟨m, -, rfl⟩ := liftMachine_ok hok; rfl
          | log row =>
            rw [hfam] at hok
            have hk := Frame.State.liftLog_keeps r.state (row.step r.context r.state.machine)
            change r.state.liftLog (row.step r.context r.state.machine) = .ok s' at hok
            rw [hok] at hk
            rw [hk.1]
          | read row =>
            rw [hfam] at hok
            have hk := Frame.State.liftRead_keeps r.context.block.rules
              (row.step r.context.block.rules r.context r.state.readView) r.state
            change r.state.liftRead r.context.block.rules
              (row.step r.context.block.rules r.context r.state.readView) = .ok s' at hok
            rw [hok] at hk
            rw [hk.1]
          | store kind =>
            cases kind with
            | persistent => exact absurd (plainOp_family_persistent hfam) hop
            | transient =>
              rw [hfam] at hok
              simp only [Family.run, Frame.State.liftStore] at hok
              split at hok
              · cases hok
              · rename_i m touch ht
                cases hok
                obtain ⟨key, v, _, -, -, -, -, -, htw⟩ := TstoreRow.step_ok ht
                rw [applyStoreTouch_state_of_transient _ _ (by rw [htw])]
                rfl

private theorem segNodes_cons_of_parentNext {n nx m : Frame.Run.Node}
    (hpn : n.parentNext = some nx) (hm : m ∈ Frame.Run.spine nx.run) :
    V4.Proof.segNodes n m = n :: V4.Proof.segNodes nx m := by
  obtain ⟨P, hP⟩ := spine_split_of_mem hm
  have hlen : (Frame.Run.spine m.run).length ≤ (Frame.Run.spine nx.run).length := by
    rw [hP, List.length_append]; omega
  unfold V4.Proof.segNodes
  rw [spine_of_parentNext_some hpn, List.length_cons,
    show (Frame.Run.spine nx.run).length + 1 - (Frame.Run.spine m.run).length + 1 =
      ((Frame.Run.spine nx.run).length - (Frame.Run.spine m.run).length + 1) + 1 by omega,
    List.take_succ_cons]

private theorem segNodes_spine_sub :
    ∀ k (n m : Frame.Run.Node), (Frame.Run.spine n.run).length ≤ k →
      m ∈ Frame.Run.spine n.run →
      ∀ x ∈ V4.Proof.segNodes n m, x ∈ Frame.Run.spine n.run ∧ m ∈ Frame.Run.spine x.run
  | 0, n, m, hl, hm, _, _ => by
    rw [Nat.le_zero, List.length_eq_zero_iff] at hl
    rw [hl] at hm; cases hm
  | k + 1, n, m, hl, hm, x, hx => by
    by_cases hmn : m = n
    · subst hmn
      have hhead : (Frame.Run.spine m.run).head? = some m := by
        cases hpn : m.parentNext with
        | none => rw [spine_of_parentNext_none hpn]; rfl
        | some nx => rw [spine_of_parentNext_some hpn]; rfl
      have hseg : V4.Proof.segNodes m m = [m] := by
        unfold V4.Proof.segNodes
        rw [Nat.sub_self, Nat.zero_add]
        cases hsp : Frame.Run.spine m.run with
        | nil => rw [hsp] at hhead; cases hhead
        | cons hd tl =>
          rw [hsp] at hhead
          obtain ⟨rfl⟩ := Option.some.inj hhead
          rfl
      rw [hseg, List.mem_singleton] at hx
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
        rw [segNodes_cons_of_parentNext hpn hmx, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ⟨mem_spine_self _, hm⟩
        · have ih := segNodes_spine_sub k nx m
            (by rw [spine_of_parentNext_some hpn, List.length_cons] at hl; omega)
            hmx x hx'
          exact ⟨by rw [spine_of_parentNext_some hpn]; exact List.mem_cons_of_mem _ ih.1, ih.2⟩

private theorem isRanCall_false_of_segEndN {n m x : Frame.Run.Node} (hend : V4.Proof.SegEndN n m)
    (hx : x ∈ V4.Proof.segNodes n m) (hne : x ≠ m) : IsRanCall x = false := by
  have hsp := segNodes_spine_sub _ n m (Nat.le_refl _) hend.1 x hx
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

private theorem segment_sload_eq_aux :
    ∀ len (n m : Frame.Run.Node) {a : Address} {k : U256},
      (Frame.Run.spine n.run).length ≤ len →
      m ∈ Frame.Run.spine n.run →
      ((n.start.state.world.state.get a).code.size ≠ 0) →
      (∀ x ∈ V4.Proof.segNodes n m, x ≠ m → IsRanCall x = false) →
      (∀ x ∈ V4.Proof.segNodes n m, x ≠ m → IsSStoreNode x → SStoreKey x ≠ k) →
      ((m.start.state.world.state.get a).storage.get k =
        (n.start.state.world.state.get a).storage.get k)
  | 0, n, m, _, _, hl, hm, _, _, _ => by
    rw [Nat.le_zero, List.length_eq_zero_iff] at hl
    rw [hl] at hm; cases hm
  | len + 1, n, m, a, k, hl, hm, hcode, hnoran, hnos => by
    by_cases hmn : m = n
    · subst hmn; rfl
    · have hne_nm : n ≠ m := Ne.symm hmn
      cases hpn : n.parentNext with
      | none =>
        rw [spine_of_parentNext_none hpn, List.mem_singleton] at hm
        exact absurd hm hmn
      | some nx =>
        have hmx : m ∈ Frame.Run.spine nx.run := by
          rw [spine_of_parentNext_some hpn] at hm
          exact (List.mem_cons.mp hm).resolve_left hmn
        have hn_seg : n ∈ V4.Proof.segNodes n m := by
          rw [segNodes_cons_of_parentNext hpn hmx]
          exact List.mem_cons_self
        have hnr : IsRanCall n = false := hnoran n hn_seg hne_nm
        have hstep_code_sload :
            (nx.start.state.world.state.get a).storage.get k =
              (n.start.state.world.state.get a).storage.get k ∧
            (nx.start.state.world.state.get a).code.size ≠ 0 := by
          rcases parentNext_head_not_ran hpn hnr with ⟨pc', s', hh, hs'⟩ | ⟨f, res, pc', s', hh, hs'⟩
          · rcases n with ⟨st, ex, run⟩
            cases run with
            | next hst_step rest =>
              rename_i pcNext stNext
              simp only [Frame.Run.Node.head, Frame.Run.Head.next.injEq] at hh
              obtain ⟨rfl, rfl⟩ := hh
              simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
              subst hpn
              have hsc := step_code hcode hst_step
              dsimp only [StepCode] at hsc
              have hsl : (stNext.world.state.get a).storage.get k =
                  (st.state.world.state.get a).storage.get k := by
                refine step_next_sload_eq_of_ne hcode hst_step fun hgo _ => ?_
                have his : IsSStoreNode ⟨st, ex, .next hst_step rest⟩ :=
                  ⟨by change st.context.code.getOp st.pc = _; exact hgo, pcNext, stNext, rfl⟩
                exact hnos ⟨st, ex, .next hst_step rest⟩ hn_seg hne_nm his
              exact ⟨hsl, by rw [hsc]; exact hcode⟩
            | halt _ => cases hh
            | callDone _ _ _ _ => cases hh
            | callRan _ _ _ _ _ => cases hh
            | callDoneEnd _ _ _ => cases hh
            | callRanEnd _ _ _ _ => cases hh
          · have hd : IsDoneCall n = true := by
              unfold IsDoneCall; rw [hh]
            have hkept := parentNext_done_keeps hd hpn (protected_of_code hcode)
            exact ⟨by rw [hkept.storage], by rw [hkept.code]; exact hcode⟩
        have hseg_tail : ∀ x ∈ V4.Proof.segNodes nx m, x ∈ V4.Proof.segNodes n m := by
          intro x hx
          rw [segNodes_cons_of_parentNext hpn hmx]
          exact List.mem_cons_of_mem _ hx
        have ih := segment_sload_eq_aux len nx m
          (by rw [spine_of_parentNext_some hpn, List.length_cons] at hl; omega)
          hmx hstep_code_sload.2
          (fun x hx => hnoran x (hseg_tail x hx))
          (fun x hx => hnos x (hseg_tail x hx))
        exact ih.trans hstep_code_sload.1

/-- **Segment `sload` preservation.** Along a segment `n … m` (`SegEndN n m`) whose start world
gives `a` nonempty code, if no `SSTORE` strictly before `m` writes slot `k`, then `a`'s storage
slot `k` at `m` equals its value at `n`. -/
theorem segment_sload_eq_of_sstore_ne {n m : Frame.Run.Node} (hend : V4.Proof.SegEndN n m)
    {a : Address} {k : Nat} (hk : k < 2 ^ 256)
    (hcode : ((V4.Proof.nodeWorldN n).state.get a).code.size ≠ 0)
    (hnos : ∀ w ∈ V4.Proof.segNodes n m, w ≠ m → IsSStoreNode w → (SStoreKey w).toNat ≠ k) :
    sload a (V4.Proof.nodeWorldN m) k = sload a (V4.Proof.nodeWorldN n) k := by
  have heq := segment_sload_eq_aux (Frame.Run.spine n.run).length n m (k := k.toU256)
    (Nat.le_refl _) hend.1 hcode
    (fun x hx hne => isRanCall_false_of_segEndN hend hx hne)
    (fun w hw hne hss heqk => hnos w hw hne hss (by
      rw [heqk, U256.toNat_toU256_of_lt hk]))
  unfold sload V4.Proof.nodeWorldN
  rw [heq]

/-! ### Every `okS` key of `swap` has a `V4.Proof.StoreOrigin` -/

private theorem zero_eq : Nat.toU256 0 = (0 : U256) := rfl

private theorem poolPreOfId_bytes (idPre : Bytes) :
    (keccakBytes idPre).toBytes ++ (Nat.toU256 6).toBytes = V4.Proof.poolPreOfId idPre := by
  unfold V4.Proof.poolPreOfId mapPre
  rw [show keccakN idPre = (keccakBytes idPre).toNat from rfl, wordOf_toNat,
    show wordOf 6 = (Nat.toU256 6).toBytes from rfl]

private theorem hashSlot_poolPreOfId (idPre : Bytes) (off : Nat) (hoff : off < 2 ^ 256) :
    hashSlot (V4.Proof.poolPreOfId idPre) off =
      (keccakTwoWords (keccakBytes idPre) (Nat.toU256 6) + Nat.toU256 off).toNat := by
  rw [← poolPreOfId_bytes]
  exact hashSlot_mapPre (keccakBytes idPre) (Nat.toU256 6) off hoff

private theorem pool_storeOrigin {idPre : Bytes} {H : List Bytes} {off : Nat} (hoff : off < 8)
    (hid : idPre ∈ H) (hmem : (keccakBytes idPre + Nat.toU256 0).toBytes ++ (Nat.toU256 6).toBytes ∈ H) :
    V4.Proof.StoreOrigin H (keccakTwoWords (keccakBytes idPre + Nat.toU256 0) (Nat.toU256 6) +
      Nat.toU256 off).toNat := by
  rw [zero_eq, U256.add_zero] at hmem ⊢
  rw [poolPreOfId_bytes] at hmem
  exact .inr ⟨V4.Proof.poolPreOfId idPre, hmem, off, hoff,
    (hashSlot_poolPreOfId idPre off (Nat.lt_trans hoff (by decide))).symm, .pool idPre hid⟩

private theorem tick_storeOrigin {idPre : Bytes} {H : List Bytes} {x : U256} {off : Nat}
    (hoff : off < 8) (hid : idPre ∈ H)
    (hpmem : (keccakBytes idPre + Nat.toU256 0).toBytes ++ (Nat.toU256 6).toBytes ∈ H)
    (hmem : x.toBytes ++ (keccakTwoWords (keccakBytes idPre + Nat.toU256 0) (Nat.toU256 6) +
      Nat.toU256 4).toBytes ∈ H) :
    V4.Proof.StoreOrigin H (keccakTwoWords x
      (keccakTwoWords (keccakBytes idPre + Nat.toU256 0) (Nat.toU256 6) + Nat.toU256 4) +
      Nat.toU256 off).toNat := by
  rw [zero_eq, U256.add_zero] at hpmem hmem ⊢
  rw [poolPreOfId_bytes] at hpmem
  have hy : (keccakTwoWords (keccakBytes idPre) (Nat.toU256 6) + Nat.toU256 4).toNat =
      hashSlot (V4.Proof.poolPreOfId idPre) 4 :=
    (hashSlot_poolPreOfId idPre 4 (by decide)).symm
  have hpre : mapPre x.toBytes (hashSlot (V4.Proof.poolPreOfId idPre) 4) ∈ H := by
    rw [mapPre, ← hy, wordOf_toNat]
    exact hmem
  refine .inr ⟨mapPre x.toBytes (hashSlot (V4.Proof.poolPreOfId idPre) 4), hpre, off, hoff, ?_,
    .mapping x _ (.poolLane idPre 4 (by decide) (by decide) hid hpmem)⟩
  rw [← hy]
  exact (hashSlot_mapPre x _ off (Nat.lt_trans hoff (by decide))).symm

/-- Every key matching an accepted `okS` pattern under `(B := keccakBytes idPre)` and hashed strings
`H` containing `idPre` has a `V4.Proof.StoreOrigin H` with its mapping ancestors in `H`. -/
theorem okS_storeOrigin {idPre : Bytes} {w : U256} {H : List Bytes} {v : SVal}
    (hid : idPre ∈ H) (hv : okS v = true) (hm : v.Matches (keccakBytes idPre) H w) :
    V4.Proof.StoreOrigin H w.toNat := by
  simp only [okS, okSList, List.contains_cons, List.contains_nil, Bool.or_false,
    Bool.or_eq_true, beq_iff_eq] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [SVal.Matches] at hm
  · obtain ⟨x, y, -, rfl, hmem, rfl⟩ := hm
    have hpre : mapPre x.toBytes 1 ∈ H := by
      rw [mapPre, wordOf, show (1 : Nat).toU256 = Nat.toU256 1 from rfl]
      exact hmem
    refine .inr ⟨mapPre x.toBytes 1, hpre, 0, by decide, ?_, .mapping x 1 .fees⟩
    rw [show (1 : Nat) = (Nat.toU256 1).toNat from by decide,
      hashSlot_mapPre x (Nat.toU256 1) 0 (by decide)]
    rfl
  · obtain ⟨x, y, rfl, rfl, hmem, rfl⟩ := hm
    exact pool_storeOrigin (by decide) hid hmem
  · obtain ⟨x, y, rfl, rfl, hmem, rfl⟩ := hm
    exact pool_storeOrigin (by decide) hid hmem
  · obtain ⟨x, y, rfl, rfl, hmem, rfl⟩ := hm
    exact pool_storeOrigin (by decide) hid hmem
  · obtain ⟨x, y, rfl, rfl, hmem, rfl⟩ := hm
    exact pool_storeOrigin (by decide) hid hmem
  · obtain ⟨x, y, -, ⟨p, q, rfl, rfl, hpmem, rfl⟩, hmem, rfl⟩ := hm
    exact tick_storeOrigin (by decide) hid hpmem hmem
  · obtain ⟨x, y, -, ⟨p, q, rfl, rfl, hpmem, rfl⟩, hmem, rfl⟩ := hm
    exact tick_storeOrigin (by decide) hid hpmem hmem

/-! ### Spine-wide and segment-wide `StoreOrigin` for `swap` -/

private def swapOriginOb : NodeOb where
  sstore H w := V4.Proof.StoreOrigin H (SStoreKey w).toNat

private theorem histOk_of_storeKeys {idPre : Bytes} :
    ∀ {H : List Bytes} {l : List Frame.Run.Node},
      idPre ∈ H →
      (∀ P w L, l = P ++ w :: L →
        KeyOk (keccakBytes idPre) (H ++ P.flatMap nodePre) okS okT w) →
      HistOk swapOriginOb H l
  | _, [], _, _ => trivial
  | H, w :: ws, hid, h => by
    refine ⟨⟨fun hs => ?_, fun _ => trivial, fun _ => trivial, fun _ => trivial⟩,
      histOk_of_storeKeys (H := H ++ nodeHash w) (l := ws)
        (List.mem_append_left _ hid) (fun P x L hx => ?_)⟩
    · have hkw := h [] w ws rfl
      rw [List.flatMap_nil, List.append_nil] at hkw
      obtain ⟨v, hv, hm⟩ := hkw.1 hs.1
      exact okS_storeOrigin hid hv hm
    · have hkw := h (w :: P) x L (by rw [hx]; rfl)
      rwa [List.flatMap_cons, nodePre_eq_hashedAt, ← List.append_assoc] at hkw

/-- **Every `SSTORE` on any stopping PoolManager `swap` frame** has a `V4.Proof.StoreOrigin`
against the byte strings the frame's spine hashed before that store. -/
theorem swap_spine_storeOrigin {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = [])
    (hsel : calldataWord r.context.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
    (t : Frame.Run r (.exit (.ok ex))) :
    SpineHist swapOriginOb [] ⟨r, .ok ex, t⟩ := by
  obtain ⟨f, hf, hsp⟩ := lift_sound_spine cert_check (cert_law _) hcode hpc hstops t
  have hprog0 : cert.prog[0]? = some t_0000_c0 := rfl
  rw [hprog0] at hf
  obtain ⟨rfl⟩ := Option.some.inj hf
  refine (c0_swap_dispatchH hsp rfl hst0 (Memory.byteEq_refl _) hsel
    (fun nd' _ _ mem hs' hc' hst' hm' hfmp => ?_)).spineHist
  refine c236_to_swapTail hs' hc' hst' hm' hfmp
    fun nx H' w1 w2 w3 w4 w5 w6 rest' hs_tail hc_tail hst_tail hmem_id => ?_
  have hk := swapTail_storeKeysOk (H := H') hs_tail hst_tail (fun _ h => by cases h)
  exact ⟨H', fun _ => histOk_of_storeKeys hmem_id hk, fun _ h => by cases h⟩

private theorem segStartDone_mem {F n : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (h : V4.Proof.SegStartDone F prev n) : n ∈ Frame.Run.spine F.run := by
  rcases h with ⟨-, rfl⟩ | ⟨c, -, hc, -, hpn⟩ | ⟨-, hn, -⟩
  · exact mem_spine_self _
  · obtain ⟨P, hP⟩ := spine_split_of_mem hc
    rw [hP, spine_of_parentNext_some hpn]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (mem_spine_self _))
  · exact hn

/-- **Every `SSTORE` on a segment of a finished `swap` frame** writes a slot with
`V4.Proof.StoreOrigin (S ++ segPreN n m)`. -/
theorem swap_segment_storeOrigin {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : Blanc.Chain.calldataSelector F.start.context.calldata = V4.selSwap)
    (hstart : V4.Proof.SegStartDone F prev n) (hend : V4.Proof.SegEndN n m)
    {S : List Bytes}
    (hS : ∀ P, Frame.Run.spine F.run = P ++ Frame.Run.spine n.run →
      ∀ x ∈ P.filterMap (fun y => hashedAt? (bare y)), x ∈ S) :
    ∀ w ∈ V4.Proof.segNodes n m, IsSStoreNode w →
      V4.Proof.StoreOrigin (S ++ V4.Proof.segPreN n m) (SStoreKey w).toNat := by
  rcases F with ⟨r, out, t⟩
  rcases out with _ | ⟨o, s⟩ | _ | _ <;> simp only [Frame.rawFinished, Bool.false_eq_true] at hfin
  have hsel' := calldataWord_shr_of_selector (hsel.trans selSwap_eq) (by decide)
  have hh := swap_spine_storeOrigin (hF.code.trans code_eq_managerCode.symm) hF.entered.pc
    (show Stops (.finished o s) from trivial) hF.entered.stack hsel' t
  obtain ⟨Pn, hPn⟩ := spine_split_of_mem (segStartDone_mem hstart)
  intro w hw hss
  have hmem_w : w ∈ Frame.Run.spine t := by
    have hwn := (segNodes_spine_sub _ n m (Nat.le_refl _) hend.1 w hw).1
    change Frame.Run.spine t = Pn ++ Frame.Run.spine n.run at hPn
    rw [hPn]
    exact List.mem_append_right _ hwn
  obtain ⟨j, hj, hAt⟩ := hh.mem hmem_w
  have ho := hAt.1 hss
  rw [List.nil_append] at ho
  obtain ⟨Q, R, hQ⟩ := List.append_of_mem hw
  have hseg : V4.Proof.segNodes n m = (Frame.Run.spine n.run).take
      ((Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1) := rfl
  have hsp : Frame.Run.spine t = (Pn ++ Q) ++ w :: (R ++ (Frame.Run.spine n.run).drop
      ((Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1)) := by
    have h := List.take_append_drop
      ((Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1) (Frame.Run.spine n.run)
    rw [← hseg, hQ] at h
    change Frame.Run.spine t = Pn ++ Frame.Run.spine n.run at hPn
    rw [hPn]
    conv_lhs => rw [← h]
    simp only [List.append_assoc, List.cons_append]
  have hidx : (Frame.Run.spine t)[(Pn ++ Q).length]? = some w := by
    rw [hsp, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  have hjeq := Blanc.Chain.spine_index_unique t hj hidx
  have huniq : (Frame.Run.spine t).take j = Pn ++ Q := by
    rw [hjeq, hsp, List.take_left]
  refine ho.mono fun x hx => ?_
  rw [huniq, List.filterMap_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact List.mem_append_left _ (hS Pn hPn x hx)
  · refine List.mem_append_right _ ?_
    obtain ⟨y, hy, hxy⟩ := List.mem_filterMap.mp hx
    exact List.mem_filterMap.mpr ⟨y, by rw [hQ]; exact List.mem_append_left _ hy, hxy⟩

/-- **`SegmentEffectStatic.persistentFrame` for every `swap` segment**: a manager persistent
storage slot below `2 ^ 256` without a `StoreOrigin` in `S ++ segPreN n m` keeps its value
across any segment `n … m` of a finished PoolManager `swap` frame. -/
theorem swap_segment_persistentFrame {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : Blanc.Chain.calldataSelector F.start.context.calldata = V4.selSwap)
    (hstart : V4.Proof.SegStartDone F prev n) (hend : V4.Proof.SegEndN n m)
    {S : List Bytes}
    (hS : ∀ P, Frame.Run.spine F.run = P ++ Frame.Run.spine n.run →
      ∀ x ∈ P.filterMap (fun y => hashedAt? (bare y)), x ∈ S)
    (hcode_mgr : ((V4.Proof.nodeWorldN n).state.get V4.manager).code.size ≠ 0) :
    ∀ k < 2 ^ 256, ¬ V4.Proof.StoreOrigin (S ++ V4.Proof.segPreN n m) k →
      sload V4.manager (V4.Proof.nodeWorldN m) k = sload V4.manager (V4.Proof.nodeWorldN n) k := by
  intro k hk hno
  refine segment_sload_eq_of_sstore_ne hend hk hcode_mgr fun w hw _ hss heqk => ?_
  have horig := swap_segment_storeOrigin hF hfin hsel hstart hend hS w hw hss
  rw [heqk] at horig
  exact hno horig

end Blanc.Lift.UniswapV4.PoolManager

import Blanc.Lift.SpineStorage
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

/-- A single non-branching `step` preserves account `a`'s storage slot `k` (assuming `a` holds
nonempty code, and `SSTORE` at `a` does not target slot `k`). -/
theorem step_next_sload_eq_of_ne {r : Frame.Running} {pc' : Nat} {s' : Frame.State}
    {a : Address} {k : U256}
    (hcode : (r.state.world.state.get a).code.size ≠ 0)
    (hs : step r = .ok (.next pc' s'))
    (hne : r.context.code.getOp r.pc = some (.next (.plain .sstore)) →
      r.context.recipient = a → r.state.stack.headD 0 ≠ k) :
    (s'.world.state.get a).storage.get k = (r.state.world.state.get a).storage.get k :=
  next_sload_eq (.inl hcode) hs hne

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

private theorem segNodes_self {n : Frame.Run.Node} : V4.Proof.segNodes n n = [n] := by
  unfold V4.Proof.segNodes
  rw [Nat.sub_self, Nat.zero_add]
  cases hpn : n.parentNext with
  | none => rw [spine_of_parentNext_none hpn]; rfl
  | some nx => rw [spine_of_parentNext_some hpn]; rfl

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
      rw [segNodes_self, List.mem_singleton] at hx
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

/-- A node of a segment has the end node in its remaining spine. -/
theorem segNodes_reachesEnd {n m w : Frame.Run.Node} (finish : V4.Proof.SegEndN n m)
    (member : w ∈ V4.Proof.segNodes n m) : m ∈ Frame.Run.spine w.run :=
  (segNodes_spine_sub _ n m (Nat.le_refl _) finish.1 w member).2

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

private theorem segment_storage_aux {a : Address} {k : U256} {P : U256 → Prop} :
    ∀ len (n m : Frame.Run.Node),
      (Frame.Run.spine n.run).length ≤ len →
      m ∈ Frame.Run.spine n.run →
      (n.start.state.world.state.get a).code.size ≠ 0 →
      (∀ x ∈ V4.Proof.segNodes n m, x ≠ m → IsRanCall x = false) →
      P ((n.start.state.world.state.get a).storage.get k) →
      (∀ x ∈ V4.Proof.segNodes n m, x ≠ m → IsSStoreNode x →
        x.start.context.recipient = a → SStoreKey x = k →
        (x.start.state.world.state.get a).code.size ≠ 0 →
        ∀ nx, x.parentNext = some nx → P ((nx.start.state.world.state.get a).storage.get k)) →
      (∀ x ∈ V4.Proof.segNodes n m, P ((x.start.state.world.state.get a).storage.get k) ∧
        (x.start.state.world.state.get a).code.size ≠ 0) ∧
        P ((m.start.state.world.state.get a).storage.get k)
  | 0, n, m, hl, hm, _, _, _, _ => by
    rw [Nat.le_zero, List.length_eq_zero_iff] at hl
    rw [hl] at hm; cases hm
  | len + 1, n, m, hl, hm, hcode, hnoran, initial, writes => by
    by_cases hmn : m = n
    · subst hmn
      exact ⟨by simpa only [segNodes_self, List.mem_singleton, forall_eq] using ⟨initial, hcode⟩, initial⟩
    · have hne_nm : n ≠ m := Ne.symm hmn
      cases hpn : n.parentNext with
      | none =>
        rw [spine_of_parentNext_none hpn, List.mem_singleton] at hm
        exact absurd hm hmn
      | some nx =>
        have hmx : m ∈ Frame.Run.spine nx.run := by
          rw [spine_of_parentNext_some hpn] at hm
          exact (List.mem_cons.mp hm).resolve_left hmn
        have split := segNodes_cons_of_parentNext hpn hmx
        have hn_seg : n ∈ V4.Proof.segNodes n m := by
          rw [split]
          exact List.mem_cons_self
        have hnr : IsRanCall n = false := hnoran n hn_seg hne_nm
        have next_ok : P ((nx.start.state.world.state.get a).storage.get k) ∧
            (nx.start.state.world.state.get a).code.size ≠ 0 := by
          rcases parentNext_head_not_ran hpn hnr with ⟨pc', s', hh, hs'⟩ | ⟨f, res, pc', s', hh, hs'⟩
          · rcases n with ⟨st, ex, run⟩
            cases run with
            | next hst_step rest =>
              rename_i pcNext stNext
              simp only [Frame.Run.Node.head, Frame.Run.Head.next.injEq] at hh
              obtain ⟨rfl, rfl⟩ := hh
              have hsc := step_code hcode hst_step
              dsimp only [StepCode] at hsc
              have result : P ((stNext.world.state.get a).storage.get k) := by
                by_cases touches : st.context.code.getOp st.pc = some (.next (.plain .sstore)) ∧
                    st.context.recipient = a ∧ st.state.stack.headD 0 = k
                · obtain ⟨op, recipient, key⟩ := touches
                  have store : IsSStoreNode ⟨st, ex, .next hst_step rest⟩ :=
                    ⟨op, pcNext, stNext, rfl⟩
                  have written := writes _ hn_seg hne_nm store recipient key hcode nx hpn
                  simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
                  subst nx
                  exact written
                · have storage := step_next_sload_eq_of_ne hcode hst_step
                    (fun op recipient key => touches ⟨op, recipient, key⟩)
                  rw [storage]
                  exact initial
              simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
              subst nx
              exact ⟨result, by rw [hsc]; exact hcode⟩
            | halt _ => cases hh
            | callDone _ _ _ _ => cases hh
            | callRan _ _ _ _ _ => cases hh
            | callDoneEnd _ _ _ => cases hh
            | callRanEnd _ _ _ _ => cases hh
          · have hd : IsDoneCall n = true := by
              unfold IsDoneCall; rw [hh]
            have hkept := parentNext_done_keeps hd hpn (protected_of_code hcode)
            exact ⟨by rw [hkept.storage]; exact initial, by rw [hkept.code]; exact hcode⟩
        have inFull : ∀ x ∈ V4.Proof.segNodes nx m, x ∈ V4.Proof.segNodes n m := by
          intro x hx
          rw [split]
          exact List.mem_cons_of_mem _ hx
        have ih := segment_storage_aux len nx m
          (by rw [spine_of_parentNext_some hpn, List.length_cons] at hl; omega)
          hmx next_ok.2 (fun x hx => hnoran x (inFull x hx)) next_ok.1
          (fun x hx => writes x (inFull x hx))
        refine ⟨?_, ih.2⟩
        intro x hx
        rw [split, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨initial, hcode⟩
        · exact ih.1 x hx

/-- The successor of a storing node contains its stack value at the stored key of the
recipient's account. Other keys and existing code are preserved. -/
theorem sstoreNode_post_world {ss ssNext : Frame.Run.Node} {a : Address}
    (hss : IsSStoreNode ss) (hpn : ss.parentNext = some ssNext)
    (hrec : ss.start.context.recipient = a)
    (hcode : (ss.start.state.world.state.get a).code.size ≠ 0) :
    (ssNext.start.state.world.state.get a).storage.get (SStoreKey ss) = SStoreVal ss ∧
      (∀ k', k' ≠ SStoreKey ss →
        (ssNext.start.state.world.state.get a).storage.get k' =
          (ss.start.state.world.state.get a).storage.get k') ∧
      (ssNext.start.state.world.state.get a).code.size ≠ 0 := by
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

/-- An invariant on a protected account's slot holds at every instruction when it holds at
entry and for each value stored at that slot. -/
theorem segment_storage_invariant {n m : Frame.Run.Node} (finish : V4.Proof.SegEndN n m)
    {a : Address} {k : U256} {P : U256 → Prop}
    (code : (n.start.state.world.state.get a).code.size ≠ 0)
    (initial : P ((n.start.state.world.state.get a).storage.get k))
    (writes : ∀ x ∈ V4.Proof.segNodes n m, x ≠ m → IsSStoreNode x →
      x.start.context.recipient = a → SStoreKey x = k → P (SStoreVal x)) :
    ∀ x ∈ V4.Proof.segNodes n m, P ((x.start.state.world.state.get a).storage.get k) := by
  intro x member
  refine ((segment_storage_aux (P := P) _ n m (Nat.le_refl _) finish.1 code
    (fun _ hx hne => isRanCall_false_of_segEndN finish hx hne) initial ?_).1 x member).1
  intro y hy notEnd store recipient key coded nx next
  rw [← key, (sstoreNode_post_world store next recipient coded).1]
  exact writes y hy notEnd store recipient key

private theorem segNodes_suffix_subset {n mid m : Frame.Run.Node}
    (midIn : mid ∈ Frame.Run.spine n.run) (endIn : m ∈ Frame.Run.spine mid.run) :
    V4.Proof.segNodes mid m ⊆ V4.Proof.segNodes n m := by
  obtain ⟨pre, split⟩ := spine_split_of_mem midIn
  obtain ⟨tail, splitTail⟩ := spine_split_of_mem endIn
  have lengths : (Frame.Run.spine m.run).length ≤ (Frame.Run.spine mid.run).length := by
    rw [splitTail, List.length_append]
    omega
  intro x member
  unfold V4.Proof.segNodes at member ⊢
  rw [split, List.length_append,
    show pre.length + (Frame.Run.spine mid.run).length - (Frame.Run.spine m.run).length + 1 =
      pre.length + ((Frame.Run.spine mid.run).length - (Frame.Run.spine m.run).length + 1) by omega,
    List.take_length_add_append]
  exact List.mem_append_right _ member

/-- After a matching store, the segment ends with any slot predicate preserved by the
subsequent matching stores. The caller supplies the predicate on the write's stack value. -/
theorem segment_storage_invariant_after_store {n m w : Frame.Run.Node}
    (finish : V4.Proof.SegEndN n m) {a : Address} {k : U256} {P : U256 → Prop}
    (code : (n.start.state.world.state.get a).code.size ≠ 0)
    (member : w ∈ V4.Proof.segNodes n m) (ne : w ≠ m)
    (store : IsSStoreNode w) (recipient : w.start.context.recipient = a) (key : SStoreKey w = k)
    (stored : P (SStoreVal w))
    (writes : ∀ x ∈ V4.Proof.segNodes n m, x ∈ Frame.Run.spine w.run → x ≠ m → IsSStoreNode x →
      x.start.context.recipient = a → SStoreKey x = k → P (SStoreVal x)) :
    P ((m.start.state.world.state.get a).storage.get k) := by
  have protectedCode : (w.start.state.world.state.get a).code.size ≠ 0 :=
    ((segment_storage_aux (k := k) (P := fun _ => True) _ n m (Nat.le_refl _) finish.1 code
      (fun _ hx hne => isRanCall_false_of_segEndN finish hx hne) trivial
      (fun _ _ _ _ _ _ _ _ _ => trivial)).1 w member).2
  have toEnd := segNodes_reachesEnd finish member
  cases edge : w.parentNext with
  | none =>
    rw [spine_of_parentNext_none edge, List.mem_singleton] at toEnd
    exact (ne toEnd.symm).elim
  | some next =>
    have endNext : m ∈ Frame.Run.spine next.run := by
      rw [spine_of_parentNext_some edge, List.mem_cons] at toEnd
      exact toEnd.resolve_left ne.symm
    have after : Frame.Run.spine next.run ⊆ Frame.Run.spine w.run := by
      rw [spine_of_parentNext_some edge]
      exact fun _ h => List.mem_cons_of_mem _ h
    have nextIn := mem_spine_trans (List.mem_of_mem_take member) (after (spine_self_mem _))
    have members := segNodes_suffix_subset nextIn endNext
    have posted := sstoreNode_post_world store edge recipient protectedCode
    refine (segment_storage_aux (P := P) _ next m (Nat.le_refl _) endNext posted.2.2
      (fun _ hx hne => isRanCall_false_of_segEndN finish (members hx) hne) ?_ ?_).2
    · rw [← key, posted.1]
      exact stored
    · intro x hx hne st rec hk hcode u hu
      rw [← hk, (sstoreNode_post_world st hu rec hcode).1]
      exact writes x (members hx) (after (List.mem_of_mem_take hx)) hne st rec hk

/-- If every write to a segment's protected slot has the same observed value,
the observation at each instruction agrees with entry or with the endpoint. -/
theorem segment_storage_observation_eq_start_or_end {n m : Frame.Run.Node}
    (finish : V4.Proof.SegEndN n m) {a : Address} {k : U256} {β : Type*}
    (observe : U256 → β) (value : β) (code : (n.start.state.world.state.get a).code.size ≠ 0)
    (writes : ∀ x ∈ V4.Proof.segNodes n m, x ≠ m → IsSStoreNode x →
      x.start.context.recipient = a → SStoreKey x = k → observe (SStoreVal x) = value) :
    ∀ x ∈ V4.Proof.segNodes n m,
      observe ((x.start.state.world.state.get a).storage.get k) =
        observe ((n.start.state.world.state.get a).storage.get k) ∨
      observe ((x.start.state.world.state.get a).storage.get k) =
        observe ((m.start.state.world.state.get a).storage.get k) := by
  let read (x : Frame.Run.Node) := observe ((x.start.state.world.state.get a).storage.get k)
  by_cases endValue : read m = value
  · exact segment_storage_invariant finish (P := fun word => observe word = read n ∨ observe word = read m)
      code (Or.inl rfl) (fun x member ne store recipient key =>
        Or.inr ((writes x member ne store recipient key).trans endValue.symm))
  · exact fun x member => Or.inl (segment_storage_invariant finish (P := fun word => observe word = read n)
      code rfl (fun y hy ne store recipient key => (endValue
        (segment_storage_invariant_after_store finish (P := fun word => observe word = value)
          code hy ne store recipient key (writes y hy ne store recipient key)
          (fun u hu _ => writes u hu))).elim) x member)


/-- **Segment `sload` preservation.** Along a segment `n … m` (`SegEndN n m`) whose start world
gives `a` nonempty code, if no `SSTORE` strictly before `m` writes slot `k`, then `a`'s storage
slot `k` at `m` equals its value at `n`. -/
theorem segment_sload_eq_of_sstore_ne {n m : Frame.Run.Node} (hend : V4.Proof.SegEndN n m)
    {a : Address} {k : Nat} (hk : k < 2 ^ 256)
    (hcode : ((V4.Proof.nodeWorldN n).state.get a).code.size ≠ 0)
    (hnos : ∀ w ∈ V4.Proof.segNodes n m, w ≠ m → IsSStoreNode w → (SStoreKey w).toNat ≠ k) :
    sload a (V4.Proof.nodeWorldN m) k = sload a (V4.Proof.nodeWorldN n) k := by
  have heq := (segment_storage_aux (a := a) (k := k.toU256)
    (P := fun word => word = (n.start.state.world.state.get a).storage.get k.toU256)
    _ n m (Nat.le_refl _) hend.1 hcode
    (fun x hx hne => isRanCall_false_of_segEndN hend hx hne) rfl
    (fun w hw hne hss _ heqk _ _ _ => (hnos w hw hne hss (by
      rw [heqk, U256.toNat_toU256_of_lt hk])).elim)).2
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

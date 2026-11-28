import Blanc.Lift.UniswapV4.PoolManager.KeyAnn.CheckManager
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyProvenance
import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice

/-!
# Every entry of the PoolManager: store keys under the hashed preimages

The store-key checker (`Blanc/Lift/StoreKeys.lean`) is decided from the dispatcher's selector on
(`dispatchTail`) for three selector classes (`KeyAnn/CheckManager.lean`): every selector but
`modifyLiquidity`'s and `unlock`'s (the selector `nein` those two, so the ladder's `EQ`s against
them fold to `0`), `unlock`'s, and `modifyLiquidity`'s. With the dispatcher's prefix walked by hand
(`frame_storeKeysOk`, the selector-generic form of `swap_frame_storeKeysOk`), every `SSTORE` and
`TSTORE` of a stopping manager frame pops a key the checker accepted, matched under the byte strings
the frame hashed before it:

* `SSTORE` (`attrS`): a plain slot (`0`–`6`) or a mapping hash at a record offset below 8;
* `TSTORE` (`attrT`): `NonzeroDeltaCount`, `Currency`, `ReservesOf`, a mapping hash at offset 0,
  and, for `unlock` only, the lock flag.

For `modifyLiquidity` the `SSTORE` keys are not checked (`anyKeyS`): its pool liquidity word is
`mload(0x80) + 3`, the pool's base slot spilled to the reserved memory word `0x80`, which a
memory abstraction that does not track pointers cannot follow across the function's own writes.
Its `SSTORE` keys are named by the hand walk (`modifyLiquidity_spine_stores_attributed`), without
the hashed preimages.

* `manager_segment_keys_attributed`: for every selector but `modifyLiquidity`'s, every store key
  of a segment is `Attributed (S ++ segPreN n m ++ constantPres)`;
* `modifyLiquidity_segment_transient_attributed`: the same for `modifyLiquidity`'s `TSTORE`s;
* `manager_tstore_ne_lock`: under hash separation of the frame's preimages and the constants, no
  frame but an `unlock` frame `TSTORE`s the lock flag.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.Keys SwapKeys Blanc.Chain

/-! ### The dispatcher's prefix, for any selector description -/

/-- **The checked store keys of a stopping PoolManager frame** whose selector the dispatcher's
start description `sv` matches: the dispatcher's prefix is walked by hand; from the selector on,
the checked interpretation covers the ladder, the entry and everything it calls. -/
theorem frame_storeKeysOk {ann : List (Option KState)} {okS okT : SVal → Bool} {sv : SVal}
    (hent : entriesK cert.prog cert.entries ann okS okT = true)
    (hrev : checkK cert.entries ann okS okT ⟨[.top], .top, .top⟩ t_000f_c0 = true)
    (htail : checkK cert.entries ann okS okT ⟨[sv, .top], .top, .top⟩ dispatchTail = true)
    {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = [])
    (hsel : sv.Matches 0 [] (calldataWord r.context.calldata 0 >>> 0xe0))
    (t : Frame.Run r (.exit (.ok ex))) :
    StoreKeysOk 0 [] okS okT ⟨r, .ok ex, t⟩ := by
  obtain ⟨f, hf, hsp⟩ := lift_sound_spine cert_check (cert_law _) hcode hpc hstops t
  have hprog0 : cert.prog[0]? = some t_0000_c0 := rfl
  rw [hprog0] at hf
  obtain ⟨rfl⟩ := Option.some.inj hf
  dsimp only [t_0000_c0] at hsp
  have hs0 : (⟨r, .ok ex, t⟩ : Frame.Run.Node).start.state.stack = [] := hst0
  have hc0 : (⟨r, .ok ex, t⟩ : Frame.Run.Node).start.context = r.context := rfl
  generalize (⟨r, .ok ex, t⟩ : Frame.Run.Node) = n0 at hsp hs0 hc0 ⊢
  refine StoreKeysOk.of_next hsp (by decide) (by decide) fun n1 h1 c1 hs => ?_
  have s1 := (step_push h1).1; rw [hs0] at s1
  refine StoreKeysOk.of_next hs (by decide) (by decide) fun n2 h2 c2 hs => ?_
  have s2 := (step_dup (by rw [s1]; rfl) h2).1; rw [s1] at s2
  refine StoreKeysOk.of_next hs (by decide) (by decide) fun n3 h3 c3 hs => ?_
  have s3 := (step_push h3).1; rw [s2] at s3
  refine StoreKeysOk.of_next hs (by decide) (by decide) fun n4 h4 c4 hs => ?_
  have s4 := (step_mstore s3 h4).1
  refine StoreKeysOk.of_next hs (by decide) (by decide) fun n5 h5 c5 hs => ?_
  have s5 := (step_push h5).1; rw [s4] at s5
  refine StoreKeysOk.of_next hs (by decide) (by decide) fun n6 h6 c6 hs => ?_
  have s6 := (step_calldatasize h6).1; rw [s5] at s6
  refine StoreKeysOk.of_next hs (by decide) (by decide) fun n7 h7 c7 hs => ?_
  have s7 := (step_binary (f := U256.ltCheck) rfl s6 h7).1
  refine StoreKeysOk.of_next hs (by decide) (by decide) fun n8 h8 c8 hs => ?_
  have s8 := (step_unary (f := (U256.eqCheck · 0)) rfl s7 h8).1
  refine StoreKeysOk.of_next hs (by decide) (by decide) fun n9 h9 c9 hs => ?_
  have s9 := (step_push h9).1; rw [s8] at s9
  refine StoreKeysOk.of_branch hs (fun nx d pb _ hs => ?_) (fun nx d w _ pb cx hs => ?_)
  · have sx := pb.stack_eq; rw [s9] at sx
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at sx
    exact SFunc.RunSpine.keys_of_tree hent hs hrev
      ⟨⟨[Bytes.toU256 [160]], [], by rw [← sx.2.2]; rfl, .cons trivial .nil⟩, trivial, trivial⟩
      (fun _ h => by cases h)
  · have sx := pb.stack_eq; rw [s9] at sx
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at sx
    dsimp only [t_0012_c0] at hs
    refine StoreKeysOk.of_dest hs fun m0 b0 cm0 hs => ?_
    have t0 : m0.start.state.stack = [Bytes.toU256 [0xa0]] := by
      rw [b0.stack_eq, ← sx.2.2]
    refine StoreKeysOk.of_next hs (by decide) (by decide) fun m1 g1 cm1 hs => ?_
    have t1 := (step_push g1).1; rw [t0] at t1
    refine StoreKeysOk.of_next hs (by decide) (by decide) fun m2 g2 cm2 hs => ?_
    have t2 := (step_calldataload t1 g2).1
    refine StoreKeysOk.of_next hs (by decide) (by decide) fun m3 g3 cm3 hs => ?_
    have t3 := (step_push g3).1; rw [t2] at t3
    refine StoreKeysOk.of_next hs (by decide) (by decide) fun m4 g4 cm4 hs => ?_
    have t4 := (step_binary_shift (f := fun x y => y >>> x.toNat) rfl t3 g4).1
    change SFunc.RunSpine cert m4 dispatchTail none at hs
    have hcd : m1.start.context.calldata = r.context.calldata := by
      rw [cm1, cm0, cx, c9, c8, c7, c6, c5, c4, c3, c2, c1, hc0]
    have hsel' : sv.Matches 0 [] (Bytes.toU256 (m1.start.context.calldata.sliceD
        (Bytes.toU256 []).toNat 32 0) >>> (Bytes.toU256 [0xe0]).toNat) := by
      rw [hcd]; exact hsel
    exact SFunc.RunSpine.keys_of_tree hent hs htail
      ⟨⟨[_, Bytes.toU256 [160]], [], t4, .cons (hsel'.mono fun _ h => by cases h)
        (.cons trivial .nil)⟩, trivial, trivial⟩
      (fun _ h => by cases h)

/-! ### The accepted keys are attributed -/

theorem attrS_attributed {B w : U256} {H : List Bytes} {v : SVal} (hv : attrS v = true)
    (hm : v.Matches B H w) : V4.Proof.Attributed H w.toNat := by
  cases v with
  | const c =>
    simp only [SVal.Matches] at hm
    subst hm
    exact .inl (of_decide_eq_true hv)
  | hash a b d => exact attributed_of_hash (of_decide_eq_true hv) hm
  | _ => cases hv

/-- A transient constant's word is attributed to its string. -/
theorem attributed_stringSlot {H : List Bytes} {s : String} (hs : s ∈ ["Unlocked",
    "NonzeroDeltaCount", "Currency", "ReservesOf"]) {w : U256} (hw : w = (stringSlot s).toU256) :
    V4.Proof.Attributed (H ++ V4.constantPres) w.toNat := by
  refine .inr ⟨asciiBytes s, List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩), 2 ^ 256 - 1,
    List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
  rw [hw, U256.toNat_toU256_of_lt (by unfold stringSlot; exact Nat.mod_lt _ (by decide))]
  unfold stringSlot hashSlot
  rfl

private theorem countConst_eq : Nat.toU256 0x7d4b3164c6e45b97e7d87b7125a44c5828d005af88f9d751cfd78729c5d99a0b =
    (stringSlot "NonzeroDeltaCount").toU256 := by
  rw [show Nat.toU256 0x7d4b3164c6e45b97e7d87b7125a44c5828d005af88f9d751cfd78729c5d99a0b =
    countSlotU256 by decide +kernel, countSlotU256_eq]; rfl

private theorem currencyConst_eq : Nat.toU256 0x27e098c505d44ec3574004bca052aabf76bd35004c182099d8c575fb238593b9 =
    (stringSlot "Currency").toU256 := by
  rw [show Nat.toU256 0x27e098c505d44ec3574004bca052aabf76bd35004c182099d8c575fb238593b9 =
    syncedCurrencySlotU256 by decide +kernel, syncedCurrencySlotU256_eq]; rfl

private theorem reservesConst_eq : Nat.toU256 0x1e0745a7db1623981f0b2a5d4232364c00787266eb75ad546f190e6cebe9bd95 =
    (stringSlot "ReservesOf").toU256 := by
  rw [show Nat.toU256 0x1e0745a7db1623981f0b2a5d4232364c00787266eb75ad546f190e6cebe9bd95 =
    syncedReserveSlotU256 by decide +kernel, syncedReserveSlotU256_eq]; rfl

private theorem lockConst_eq : attrT.lockSlot' = (stringSlot "Unlocked").toU256 := by
  rw [show attrT.lockSlot' = unlockedSlotU256 by decide +kernel, unlockedSlotU256_eq]; rfl

theorem attrT_attributed {B w : U256} {H : List Bytes} {lock : Bool} {v : SVal}
    (hv : attrT lock v = true) (hm : v.Matches B H w) :
    V4.Proof.Attributed (H ++ V4.constantPres) w.toNat := by
  cases v with
  | const c =>
    simp only [SVal.Matches] at hm
    subst hm
    simp only [attrT, transientConsts, List.contains_cons, List.contains_nil, Bool.or_false,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with (rfl | rfl | rfl) | ⟨-, rfl⟩
    · exact attributed_stringSlot (by decide) countConst_eq
    · exact attributed_stringSlot (by decide) currencyConst_eq
    · exact attributed_stringSlot (by decide) reservesConst_eq
    · exact attributed_stringSlot (by decide) lockConst_eq
  | hash a b d =>
    simp only [attrT, beq_iff_eq] at hv
    subst hv
    exact attributed_mono (fun _ hx => List.mem_append_left _ hx) (attributed_of_hash (by decide) hm)
  | _ => cases hv

/-! ### From checked keys to a segment -/

/-- **From a frame's checked store keys to a segment of it.** If every store key of a frame `F` is
accepted, every store on the segment `n … m` pops an accepted key matched under
`S ++ segPreN n m` (`hS`: what `F` hashed before `n` is in `S`). -/
theorem segment_keyOk {okS okT : SVal → Bool} {F : Frame.Run.Node}
    (hk : StoreKeysOk 0 [] okS okT F)
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (hstart : V4.Proof.SegStartAt F prev n) {S : List Bytes}
    (hS : ∀ P, Frame.Run.spine F.run = P ++ Frame.Run.spine n.run →
      ∀ x ∈ P.filterMap (fun y => hashedAt? (bare y)), x ∈ S) :
    ∀ w ∈ V4.Proof.segNodes n m, KeyOk 0 (S ++ V4.Proof.segPreN n m) okS okT w := by
  obtain ⟨Pn, hPn⟩ := spine_split_of_mem (segStartAt_mem hstart)
  intro w hw
  obtain ⟨Q, R, hQ⟩ := List.append_of_mem hw
  have hseg : V4.Proof.segNodes n m = (Frame.Run.spine n.run).take
      ((Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1) := rfl
  have hsp : Frame.Run.spine F.run = (Pn ++ Q) ++ w :: (R ++ (Frame.Run.spine n.run).drop
      ((Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1)) := by
    have h := List.take_append_drop
      ((Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1) (Frame.Run.spine n.run)
    rw [← hseg, hQ] at h
    rw [hPn]
    conv_lhs => rw [← h]
    simp only [List.append_assoc, List.cons_append]
  refine (hk (Pn ++ Q) w _ hsp).mono fun x hx => ?_
  rw [List.nil_append, List.flatMap_append, List.mem_append, mem_flatMap_nodePre,
    mem_flatMap_nodePre] at hx
  rcases hx with hx | hx
  · exact List.mem_append_left _ (hS Pn hPn x hx)
  · refine List.mem_append_right _ ?_
    obtain ⟨y, hy, hxy⟩ := List.mem_filterMap.mp hx
    exact List.mem_filterMap.mpr ⟨y, by rw [hQ]; exact List.mem_append_left _ hy, hxy⟩

private theorem attrS_attributed' {v : SVal} {w : U256} {H : List Bytes} (hv : attrS v = true)
    (hm : v.Matches 0 H w) : V4.Proof.Attributed (H ++ V4.constantPres) w.toNat :=
  attributed_mono (fun _ hx => List.mem_append_left _ hx) (attrS_attributed hv hm)

/-! ### Every entry -/

/-- The selector of a frame's calldata. -/
abbrev selectorOf (r : Frame.Running) : U256 := calldataWord r.context.calldata 0 >>> 0xe0

theorem attrT_lock {v : SVal} (hv : attrT false v = true) : attrT true v = true := by
  cases v with
  | const c =>
    simp only [attrT, Bool.false_and, Bool.or_false] at hv
    simp only [attrT, hv, Bool.true_or]
  | hash a b d => exact hv
  | _ => cases hv

/-- **Every store key of a stopping PoolManager frame, for every selector but
`modifyLiquidity`'s, matched under the hashed preimages**: `SSTORE` keys by `attrS`, `TSTORE` keys
by `attrT` (the lock flag only for `unlock`). -/
theorem manager_frame_storeKeysOk {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = []) (hml : selectorOf r ≠ Nat.toU256 0x5a6bcfda)
    (t : Frame.Run r (.exit (.ok ex))) :
    StoreKeysOk 0 [] attrS (attrT true) ⟨r, .ok ex, t⟩ := by
  by_cases hu : selectorOf r = Nat.toU256 0x48c89491
  · exact frame_storeKeysOk unlockAnn_ok unlockRevert_ok unlockTail_ok hcode hpc hstops hst0 hu t
  · have hk := frame_storeKeysOk (sv := .nein [Nat.toU256 0x5a6bcfda, Nat.toU256 0x48c89491])
      mgrAnn_ok mgrRevert_ok mgrTail_ok hcode hpc hstops hst0
      (by simp only [SVal.Matches, List.mem_cons, List.not_mem_nil, or_false, not_or];
          exact ⟨hml, hu⟩) t
    intro P w L hsp
    have h := hk P w L hsp
    exact ⟨h.1, fun ht => (h.2 ht).elim fun v ⟨hv, hm⟩ => ⟨v, attrT_lock hv, hm⟩⟩

/-- **R3 for every entry but `modifyLiquidity`.** For a stopping PoolManager frame `F` whose
selector is not `modifyLiquidity`'s and a segment start `n` of it, with `S` holding what `F`'s
spine hashed before `n`: every `SSTORE` and `TSTORE` on the segment writes a word attributed to
`S ++ segPreN n m ++ constantPres`. -/
theorem manager_segment_keys_attributed {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = []) (hml : selectorOf r ≠ Nat.toU256 0x5a6bcfda)
    (t : Frame.Run r (.exit (.ok ex)))
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (hstart : V4.Proof.SegStartAt ⟨r, .ok ex, t⟩ prev n) {S : List Bytes}
    (hS : ∀ P, Frame.Run.spine t = P ++ Frame.Run.spine n.run →
      ∀ x ∈ P.filterMap (fun y => hashedAt? (bare y)), x ∈ S) :
    ∀ w ∈ V4.Proof.segNodes n m,
      (w.start.context.code.getOp w.start.pc = some (.next (.plain .sstore)) →
        V4.Proof.Attributed (S ++ V4.Proof.segPreN n m ++ V4.constantPres)
          (w.start.state.stack.headD 0).toNat) ∧
      (w.start.context.code.getOp w.start.pc = some (.next (.plain .tstore)) →
        V4.Proof.Attributed (S ++ V4.Proof.segPreN n m ++ V4.constantPres)
          (w.start.state.stack.headD 0).toNat) := by
  intro w hw
  have h := segment_keyOk (manager_frame_storeKeysOk hcode hpc hstops hst0 hml t) hstart hS w hw
  exact ⟨fun hs => (h.1 hs).elim fun _ ⟨hv, hm⟩ => attrS_attributed' hv hm,
    fun ht => (h.2 ht).elim fun _ ⟨hv, hm⟩ => attrT_attributed hv hm⟩

/-- `modifyLiquidity`'s `TSTORE` keys, matched under the hashed preimages. -/
theorem modifyLiquidity_frame_storeKeysOk {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = []) (hml : selectorOf r = Nat.toU256 0x5a6bcfda)
    (t : Frame.Run r (.exit (.ok ex))) :
    StoreKeysOk 0 [] anyKeyS (attrT false) ⟨r, .ok ex, t⟩ :=
  frame_storeKeysOk mlAnn_ok mlRevert_ok mlTail_ok hcode hpc hstops hst0 hml t

/-- **R3 for `modifyLiquidity`'s transient stores.** Every `TSTORE` on a segment of a stopping
`modifyLiquidity` frame writes a word attributed to `S ++ segPreN n m ++ constantPres`. -/
theorem modifyLiquidity_segment_transient_attributed {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = []) (hml : selectorOf r = Nat.toU256 0x5a6bcfda)
    (t : Frame.Run r (.exit (.ok ex)))
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (hstart : V4.Proof.SegStartAt ⟨r, .ok ex, t⟩ prev n) {S : List Bytes}
    (hS : ∀ P, Frame.Run.spine t = P ++ Frame.Run.spine n.run →
      ∀ x ∈ P.filterMap (fun y => hashedAt? (bare y)), x ∈ S) :
    ∀ w ∈ V4.Proof.segNodes n m,
      w.start.context.code.getOp w.start.pc = some (.next (.plain .tstore)) →
        V4.Proof.Attributed (S ++ V4.Proof.segPreN n m ++ V4.constantPres)
          (w.start.state.stack.headD 0).toNat := by
  intro w hw ht
  obtain ⟨_, hv, hm⟩ := (segment_keyOk (modifyLiquidity_frame_storeKeysOk hcode hpc hstops hst0 hml t)
    hstart hS w hw).2 ht
  exact attrT_attributed hv hm

/-! ### Only `unlock` writes the lock flag -/

/-- The checked store keys of a stopping frame whose selector is neither `modifyLiquidity`'s nor
`unlock`'s: `TSTORE` keys by `attrT false` (no lock flag). -/
theorem manager_frame_storeKeysOk_noLock {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = []) (hml : selectorOf r ≠ Nat.toU256 0x5a6bcfda)
    (hu : selectorOf r ≠ Nat.toU256 0x48c89491) (t : Frame.Run r (.exit (.ok ex))) :
    StoreKeysOk 0 [] attrS (attrT false) ⟨r, .ok ex, t⟩ :=
  frame_storeKeysOk (sv := .nein [Nat.toU256 0x5a6bcfda, Nat.toU256 0x48c89491])
    mgrAnn_ok mgrRevert_ok mgrTail_ok hcode hpc hstops hst0
    (by simp only [SVal.Matches, List.mem_cons, List.not_mem_nil, or_false, not_or];
        exact ⟨hml, hu⟩) t

/-- A mapping hash's word is the hash slot of a hashed string at its offset. -/
theorem hash_toNat {B d w : U256} {H : List Bytes} {a b : SVal}
    (hm : (SVal.hash a b d).Matches B H w) : ∃ x ∈ H, w.toNat = hashSlot x d.toNat := by
  obtain ⟨x, y, -, -, hmem, rfl⟩ := hm
  refine ⟨mapPre x.toBytes y.toNat, by rw [mapPre, wordOf_toNat]; exact hmem, ?_⟩
  rw [hashSlot_mapPre x y d.toNat (U256.toNat_lt d), toU256_toNat]

private theorem lockSlot_toNat :
    unlockedSlotU256.toNat = hashSlot (asciiBytes "Unlocked") (2 ^ 256 - 1) := by
  rw [unlockedSlotU256_eq, U256.toNat_toU256_of_lt (by
    unfold V4.unlockedSlot stringSlot; exact Nat.mod_lt _ (by decide))]
  unfold V4.unlockedSlot stringSlot hashSlot
  rfl

/-- **A key `attrT false` accepts is not the lock flag**, under hash separation of the strings it
may hash and the transient constants. -/
theorem attrT_ne_lock {w : U256} {H L : List Bytes} {v : SVal} (hv : attrT false v = true)
    (hm : v.Matches 0 H w) (hH : ∀ x ∈ H, x ∈ L) (hap : V4.Proof.PreApart (L ++ V4.constantPres)) :
    w ≠ unlockedSlotU256 := by
  cases v with
  | const c =>
    simp only [SVal.Matches] at hm
    subst hm
    simp only [attrT, transientConsts, List.contains_cons, List.contains_nil, Bool.or_false,
      Bool.false_and, Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv with rfl | rfl | rfl <;> decide +kernel
  | hash a b d =>
    simp only [attrT, beq_iff_eq] at hv
    subst hv
    obtain ⟨x, hx, hw⟩ := hash_toNat hm
    intro heq
    have h := hap.1 x (List.mem_append_left _ (hH x hx)) (asciiBytes "Unlocked")
      (List.mem_append_right _ (List.mem_map.mpr ⟨"Unlocked", by decide, rfl⟩)) 0
      (List.mem_append_left _ (List.mem_range.mpr (by decide))) (2 ^ 256 - 1)
      (List.mem_append_right _ (List.mem_singleton_self _))
      (by rw [← lockSlot_toNat, ← heq, hw]; rfl)
    exact absurd h.2 (by decide)
  | _ => cases hv

/-- **Only `unlock` writes the lock flag.** In a stopping PoolManager frame whose selector is not
`unlock`'s, no `TSTORE` on the spine has the key `Lock.IS_UNLOCKED_SLOT`, if the byte strings the
frame hashes and the transient constants are hash-separated (`PreApart`). -/
theorem manager_tstore_ne_lock {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = []) (hu : selectorOf r ≠ Nat.toU256 0x48c89491)
    (t : Frame.Run r (.exit (.ok ex)))
    (hap : V4.Proof.PreApart
      ((Frame.Run.spine t).filterMap (fun y => hashedAt? (bare y)) ++ V4.constantPres)) :
    ∀ w ∈ Frame.Run.spine t, w.start.context.code.getOp w.start.pc = some (.next (.plain .tstore)) →
      w.start.state.stack.headD 0 ≠ unlockedSlotU256 := by
  have hk : StoreKeysOk 0 [] (fun _ => true) (attrT false) ⟨r, .ok ex, t⟩ := by
    by_cases hml : selectorOf r = Nat.toU256 0x5a6bcfda
    · exact fun P w L hsp => ⟨fun hs => ((modifyLiquidity_frame_storeKeysOk hcode hpc hstops hst0
        hml t P w L hsp).1 hs).elim fun v ⟨_, hm⟩ => ⟨v, rfl, hm⟩,
        (modifyLiquidity_frame_storeKeysOk hcode hpc hstops hst0 hml t P w L hsp).2⟩
    · exact fun P w L hsp => ⟨fun hs => ((manager_frame_storeKeysOk_noLock hcode hpc hstops hst0
        hml hu t P w L hsp).1 hs).elim fun v ⟨_, hm⟩ => ⟨v, rfl, hm⟩,
        (manager_frame_storeKeysOk_noLock hcode hpc hstops hst0 hml hu t P w L hsp).2⟩
  intro w hw ht
  obtain ⟨P, L, hsp, hkw⟩ := hk.keyOk_of_mem hw
  obtain ⟨v, hv, hm⟩ := hkw.2 ht
  refine attrT_ne_lock hv hm (fun x hx => ?_) hap
  rw [List.nil_append, mem_flatMap_nodePre] at hx
  obtain ⟨y, hy, hxy⟩ := List.mem_filterMap.mp hx
  exact List.mem_filterMap.mpr ⟨y, by
    change Frame.Run.spine t = _ at hsp
    rw [hsp]; exact List.mem_append_left _ hy, hxy⟩

end Blanc.Lift.UniswapV4.PoolManager

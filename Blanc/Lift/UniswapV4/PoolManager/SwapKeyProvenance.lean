import Blanc.Lift.UniswapV4.PoolManager.LayoutBridgeSlices
import Blanc.Uniswap.V4.Proof.Interface

/-!
# Slice 3 (`swap`): store keys attributed to the hashed preimages (R3, provenance)

The store-key checker (`Blanc/Lift/StoreKeys.lean`) matches every key under the byte strings the
frame's spine hashed before it. This module reads that, for a stopping PoolManager `swap` frame,
in the interface's terms (`Blanc/Uniswap/V4/Proof/Interface.lean`):

* `swap_spine_keys_hashed`: along the frame's whole spine, every `SSTORE` pops a mapping hash at a
  record offset below 8 of two words whose 64 bytes the spine hashed before it (`recordKey`), and
  every `TSTORE` the nonzero-delta count or such a hash at offset 0 (`okT`). It is decided over the
  dispatcher's existing annotation `swapDispatchAnn` with the key test `recordKey`
  (`swapDispatchAnn_record`; nothing is regenerated);
* `swap_segment_keys_attributed`: for a segment `n … m` of the frame in the interface's node form,
  every store key on the segment is `Attributed (S ++ segPreN n m ++ constantPres)`, where `S`
  holds what the frame hashed before `n`.

This is **provenance**: which preimage a key hashes is "some 64 bytes hashed before", not a named
one. Loads (`SLOAD`, `TLOAD`) are not covered: the checker tests store keys only.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.Keys SwapKeys Blanc.Chain

/-! ### The node form of the hashed byte strings -/

/-- The checker's hashed byte string of a node is the history's (`hashedAt?`). -/
theorem nodePre_eq_hashedAt (n : Frame.Run.Node) : nodePre n = (hashedAt? (bare n)).toList := by
  unfold nodePre opPre hashedAt? bare Frame.Running.getOp
  dsimp only
  split <;> split
  · rename_i _ _ _ _ _ _ h2 _ _ _ _ _ _ h3
    change n.start.state.stack = _ at h3
    rw [h2] at h3
    obtain ⟨rfl, rfl, -⟩ := List.cons.inj h3 |>.imp_right List.cons.inj
    rfl
  · rename_i h1 h2 _ _ hne
    exact absurd h2 (fun h => hne _ _ _ h1 h)
  · rename_i hne _ _ _ _ _ h1 h2
    exact absurd h2 (fun h => hne _ _ _ h1 h)
  · rfl

theorem mem_flatMap_nodePre {x : Bytes} {L : List Frame.Run.Node} :
    x ∈ L.flatMap nodePre ↔ x ∈ L.filterMap fun y => hashedAt? (bare y) := by
  simp only [List.mem_flatMap, List.mem_filterMap, nodePre_eq_hashedAt,
    Option.mem_toList]

/-- A node's spine starts with the node. -/
theorem mem_spine_self (n : Frame.Run.Node) : n ∈ Frame.Run.spine n.run := by
  cases h : n.parentNext with
  | none => rw [spine_of_parentNext_none h]; exact List.mem_singleton_self _
  | some nx => rw [spine_of_parentNext_some h]; exact List.mem_cons_self

/-- A segment's start is a node of the frame's spine. -/
theorem segStartAt_mem {F n : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (h : V4.Proof.SegStartAt F prev n) : n ∈ Frame.Run.spine F.run := by
  rcases h with ⟨-, rfl⟩ | ⟨c, -, hc, -, hpn⟩ | ⟨-, hn, -⟩
  · exact mem_spine_self _
  · obtain ⟨P, hP⟩ := spine_split_of_mem hc
    rw [hP, spine_of_parentNext_some hpn]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (mem_spine_self _))
  · exact hn

/-! ### Attributed keys -/

/-- `SSTORE` keys of the record test: a mapping hash at a record offset below 8. -/
def recordKey : SVal → Bool
  | .hash _ _ d => decide (d.toNat < 8)
  | _ => false

theorem swapDispatchAnn_record :
    entriesK cert.prog cert.entries swapDispatchAnn recordKey okT = true := by
  decide +kernel

theorem revert000f_record :
    checkK cert.entries swapDispatchAnn recordKey okT ⟨[.top], .top, .top⟩ t_000f_c0 = true := by
  decide +kernel

theorem dispatchTail_record :
    checkK cert.entries swapDispatchAnn recordKey okT dispatchStart dispatchTail = true := by
  decide +kernel

theorem attributed_mono {P P' : List Bytes} (h : ∀ x ∈ P, x ∈ P') {k : Nat}
    (ha : V4.Proof.Attributed P k) : V4.Proof.Attributed P' k :=
  ha.imp_right fun ⟨x, hx, j, hj, hk⟩ => ⟨x, h x hx, j, hj, hk⟩

/-- A word matched by a mapping hash at a record offset is attributed to the hashed strings. -/
theorem attributed_of_hash {B d w : U256} {H : List Bytes} {a b : SVal} (hd : d.toNat < 8)
    (hm : (SVal.hash a b d).Matches B H w) : V4.Proof.Attributed H w.toNat := by
  obtain ⟨x, y, -, -, hmem, rfl⟩ := hm
  refine .inr ⟨mapPre x.toBytes y.toNat, by rw [mapPre, wordOf_toNat]; exact hmem, d.toNat,
    List.mem_append_left _ (List.mem_range.mpr hd), ?_⟩
  rw [hashSlot_mapPre x y d.toNat (U256.toNat_lt d), toU256_toNat]

theorem recordKey_attributed {B w : U256} {H : List Bytes} {v : SVal} (hv : recordKey v = true)
    (hm : v.Matches B H w) : V4.Proof.Attributed H w.toNat := by
  cases v with
  | hash a b d => exact attributed_of_hash (of_decide_eq_true hv) hm
  | _ => cases hv

private theorem countSlot_eq : nonzeroDeltaCountSlot.toNat = V4.countSlot := by
  have h : nonzeroDeltaCountSlot = countSlotU256 := by decide +kernel
  rw [h, countSlotU256_eq, U256.toNat_toU256_of_lt (by
    unfold V4.countSlot stringSlot; exact Nat.mod_lt _ (by decide))]

/-- An accepted `TSTORE` key is attributed to the hashed strings and the transient constants. -/
theorem okT_attributed {B w : U256} {H : List Bytes} {v : SVal} (hv : okT v = true)
    (hm : v.Matches B H w) : V4.Proof.Attributed (H ++ V4.constantPres) w.toNat := by
  simp only [okT, okTList, List.contains_cons, List.contains_nil, Bool.or_false,
    Bool.or_eq_true, beq_iff_eq] at hv
  rcases hv with rfl | rfl
  · simp only [SVal.Matches] at hm
    refine .inr ⟨asciiBytes "NonzeroDeltaCount",
      List.mem_append_right _ (List.mem_map.mpr ⟨"NonzeroDeltaCount", by decide, rfl⟩), 2 ^ 256 - 1,
      List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
    rw [hm]; exact countSlot_eq
  · exact attributed_mono (fun _ hx => List.mem_append_left _ hx)
      (attributed_of_hash (by decide) hm)

/-! ### The frame and its segments -/

/-- **Every store key of a stopping PoolManager `swap` frame is a hashed record word**, matched
under the byte strings its spine hashed before the store: `SSTORE` a mapping hash at a record
offset below 8, `TSTORE` the nonzero-delta count or a mapping hash at offset 0. -/
theorem swap_spine_keys_hashed {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = [])
    (hsel : calldataWord r.context.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
    (t : Frame.Run r (.exit (.ok ex))) :
    StoreKeysOk 0 [] recordKey okT ⟨r, .ok ex, t⟩ :=
  swap_frame_storeKeysOk swapDispatchAnn_record revert000f_record dispatchTail_record hcode hpc
    hstops hst0 hsel t

/-- **R3 at the interface.** For a stopping PoolManager `swap` frame `F` and a segment start `n`
of it (`SegStartAt`), with `S` holding what `F`'s spine hashed before `n`: every `SSTORE` and
`TSTORE` on the segment's nodes `segNodes n m` writes a word attributed to
`S ++ segPreN n m ++ constantPres` (provenance: some hashed preimage of the shape). -/
theorem swap_segment_keys_attributed {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = [])
    (hsel : calldataWord r.context.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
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
  have hk := swap_spine_keys_hashed hcode hpc hstops hst0 hsel t
  obtain ⟨Pn, hPn⟩ := spine_split_of_mem (segStartAt_mem hstart)
  intro w hw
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
  have hkw := hk (Pn ++ Q) w _ hsp
  have hsub : ∀ x ∈ [] ++ (Pn ++ Q).flatMap nodePre, x ∈ S ++ V4.Proof.segPreN n m := by
    intro x hx
    rw [List.nil_append, List.flatMap_append, List.mem_append, mem_flatMap_nodePre,
      mem_flatMap_nodePre] at hx
    rcases hx with hx | hx
    · exact List.mem_append_left _ (hS Pn hPn x hx)
    · refine List.mem_append_right _ ?_
      obtain ⟨y, hy, hxy⟩ := List.mem_filterMap.mp hx
      exact List.mem_filterMap.mpr ⟨y, by rw [hQ]; exact List.mem_append_left _ hy, hxy⟩
  have hkw' := hkw.mono hsub
  refine ⟨fun hs => ?_, fun ht => ?_⟩
  · obtain ⟨v, hv, hm⟩ := hkw'.1 hs
    exact attributed_mono (fun _ hx => List.mem_append_left _ hx) (recordKey_attributed hv hm)
  · obtain ⟨v, hv, hm⟩ := hkw'.2 ht
    exact okT_attributed hv hm

end Blanc.Lift.UniswapV4.PoolManager

import Blanc.Lift.UniswapV4.PoolManager.KeyAnn.CheckPool
import Blanc.Lift.UniswapV4.PoolManager.ManagerRecordKeys
import Blanc.Lift.UniswapV4.PoolManager.SwapStoreSlots
import Blanc.Lift.UniswapV4.PoolManager.DonateEntry

/-!
# Which entries store to a pool's state, and where `donate` stores

Two attributions of the PoolManager's `SSTORE` keys, by the store-key checker
(`KeyAnn/CheckPool.lean`):

* **No pool entry, no pool word.** On the spine of a stopping manager frame whose selector is none
  of the six pool entries' (`initialize`, `modifyLiquidity`, `swap`, `donate`, `setProtocolFee`,
  `updateDynamicLPFee`), no `SSTORE` key is a word of a pool's state: neither of its base record
  nor of a record in any of its lanes (`manager_sstore_ne_poolWord`). The checked annotation
  (`npAnn`, and `unlockAnn` decided again here under the same test) accepts only plain slots and
  mapping hashes whose base is neither `_pools`' slot `6` nor a record word of a hash based off it
  (`noPoolS`); under hash separation such a key is no pool word (`noPoolS_ne_poolWord`).
* **`donate` stores to its own pool.** Every `SSTORE` of a stopping `donate` frame writes a
  `PoolStoreSlot` of its calldata pool, against the strings hashed before it
  (`donate_spine_slots`): the prefix up to the pool id's hash is walked by hand
  (`donate_entry_decode`, `donate_entry_hashes`), and from there `donateAnn` is checked with the
  pool id as the ghost base, under `swap`'s key tests.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.Keys SwapKeys Blanc.Chain

namespace SwapKeys

theorem unlockNp_ok : entriesK cert.prog cert.entries unlockAnn noPoolS (attrT true) = true := by
  decide +kernel

theorem unlockNpRevert_ok :
    checkK cert.entries unlockAnn noPoolS (attrT true) ⟨[.top], .top, .top⟩ t_000f_c0 = true := by
  decide +kernel

theorem unlockNpTail_ok :
    checkK cert.entries unlockAnn noPoolS (attrT true) unlockStart dispatchTail = true := by
  decide +kernel

end SwapKeys

/-! ## No pool word outside the pool entries -/

/-- The selector words of the entries that name a pool by its key. -/
def poolSelWords : List U256 :=
  [Nat.toU256 0x6276cbbe, Nat.toU256 0x5a6bcfda, Nat.toU256 0xf3cd914c, Nat.toU256 0x234266d7,
    Nat.toU256 0x7e87ce7d, Nat.toU256 0x52759651]

/-- A word a `noPoolBase` description matches is not `6`, under separation. -/
theorem noPoolBase_ne_six {y : U256} {H L : List Bytes} {b : SVal} (hb : noPoolBase b = true)
    (hm : b.Matches 0 H y) (hH : ∀ x ∈ H, x ∈ L) (hap : V4.Proof.PreApart L) : y.toNat ≠ 6 := by
  cases b with
  | const c =>
    simp only [SVal.Matches] at hm
    subst hm
    simp only [noPoolBase, Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hb.2
  | hash a b' e =>
    simp only [noPoolBase, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨x, hx, hy⟩ := hash_toNat hm
    rw [hy]
    exact hap.2 x (hH x hx) e.toNat (V4.Proof.mem_slotOffsets hb.1) 6 (by decide)
  | _ => cases hb

/-- A word a `notSix` description matches is not `6`, under separation. -/
theorem notSix_ne_six {y : U256} {H L : List Bytes} {b : SVal} (hb : notSix b = true)
    (hm : b.Matches 0 H y) (hH : ∀ x ∈ H, x ∈ L) (hap : V4.Proof.PreApart L) : y.toNat ≠ 6 := by
  cases b with
  | const c =>
    simp only [SVal.Matches] at hm
    subst hm
    simp only [notSix, Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hb.2
  | hash a b' e =>
    simp only [notSix, decide_eq_true_eq] at hb
    obtain ⟨x, hx, hy⟩ := hash_toNat hm
    rw [hy]
    exact hap.2 x (hH x hx) e.toNat (V4.Proof.mem_slotOffsets hb) 6 (by decide)
  | _ => cases hb

/-- A word a `noPoolBase` description matches is no lane word of a listed pool, under
separation. -/
theorem noPoolBase_ne_lane {y : U256} {H L : List Bytes} {b : SVal} (hb : noPoolBase b = true)
    (hm : b.Matches 0 H y) (hH : ∀ x ∈ H, x ∈ L) (hap : V4.Proof.PreApart L) {key : V4.PoolKey}
    (hbase : V4.poolPre key ∈ L) {l : Nat} (hl : l < 8) : y.toNat ≠ hashSlot (V4.poolPre key) l := by
  cases b with
  | const c =>
    simp only [SVal.Matches] at hm
    subst hm
    simp only [noPoolBase, Bool.and_eq_true, decide_eq_true_eq] at hb
    exact fun he => hap.2 _ hbase l (V4.Proof.mem_slotOffsets hl) y.toNat hb.1 he.symm
  | hash a b' e =>
    simp only [noPoolBase, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨x, y', -, hb', hmem, rfl⟩ := hm
    intro he
    have key' : (keccakTwoWords x y' + e).toNat = hashSlot (mapPre x.toBytes y'.toNat) e.toNat := by
      rw [hashSlot_mapPre x y' e.toNat (U256.toNat_lt e), toU256_toNat]
    have hz : mapPre x.toBytes y'.toNat ∈ L := hH _ (by rw [mapPre, wordOf_toNat]; exact hmem)
    have h := (hap.1 _ hz _ hbase e.toNat (V4.Proof.mem_slotOffsets hb.1) l
      (V4.Proof.mem_slotOffsets hl) (key'.symm.trans he)).1
    unfold V4.poolPre at h
    have h6 := V4.Proof.mapPre_base_eq (U256.length_toBytes x) (U256.length_toBytes _)
      (U256.toNat_lt y') (by decide) h
    exact notSix_ne_six hb.2 hb' hH hap h6
  | _ => cases hb

/-- **A key `noPoolS` accepts is no word of a listed pool's state**: not of its base record, nor
of a record in any of its lanes, when the strings it may hash, that record's preimage and the
pool's base preimage are hash-separated. -/
theorem noPoolS_ne_poolWord {w : U256} {H L : List Bytes} {v : SVal} (hv : noPoolS v = true)
    (hm : v.Matches 0 H w) (hH : ∀ x ∈ H, x ∈ L) (hap : V4.Proof.PreApart L) {key : V4.PoolKey}
    (hbase : V4.poolPre key ∈ L) {x : Bytes} (hx : x ∈ L)
    (shape : x = V4.poolPre key ∨ ∃ a l, a.length = 32 ∧ l < 8 ∧ x = mapPre a (hashSlot (V4.poolPre key) l))
    {j : Nat} (hj : j ∈ slotOffsets) : w.toNat ≠ hashSlot x j := by
  cases v with
  | const c =>
    simp only [SVal.Matches] at hm
    subst hm
    simp only [noPoolS, decide_eq_true_eq] at hv
    exact fun he => hap.2 _ hx j hj w.toNat hv he.symm
  | hash a b d =>
    simp only [noPoolS, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨x', y, -, hb, hmem, rfl⟩ := hm
    intro he
    have key' : (keccakTwoWords x' y + d).toNat = hashSlot (mapPre x'.toBytes y.toNat) d.toNat := by
      rw [hashSlot_mapPre x' y d.toNat (U256.toNat_lt d), toU256_toNat]
    have hz : mapPre x'.toBytes y.toNat ∈ L := hH _ (by rw [mapPre, wordOf_toNat]; exact hmem)
    have h := (hap.1 _ hz _ hx d.toNat (V4.Proof.mem_slotOffsets hv.1) j hj (key'.symm.trans he)).1
    rcases shape with rfl | ⟨a', l, ha', hl, rfl⟩
    · unfold V4.poolPre at h
      exact noPoolBase_ne_six hv.2 hb hH hap
        (V4.Proof.mapPre_base_eq (U256.length_toBytes x') (U256.length_toBytes _) (U256.toNat_lt y)
          (by decide) h)
    · exact noPoolBase_ne_lane hv.2 hb hH hap hbase hl
        (V4.Proof.mapPre_base_eq (U256.length_toBytes x') ha' (U256.toNat_lt y)
          (V4.Proof.hashSlot_lt _ _) h)
  | _ => cases hv

/-- The checked store keys, under `noPoolS`, of a stopping PoolManager frame whose selector is
none of the pool entries'. -/
theorem manager_frame_npKeysOk {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = []) (hnp : selectorOf r ∉ poolSelWords)
    (t : Frame.Run r (.exit (.ok ex))) :
    ∀ w ∈ Frame.Run.spine t, IsSStoreNode w → ∃ P R, Frame.Run.spine t = P ++ w :: R ∧
      ∃ v, noPoolS v = true ∧ v.Matches 0 (P.flatMap nodePre) (SStoreKey w) := by
  intro w hw hs
  by_cases hu : selectorOf r = Nat.toU256 0x48c89491
  · have hk := frame_storeKeysOk unlockNp_ok unlockNpRevert_ok unlockNpTail_ok hcode hpc hstops hst0 hu t
    obtain ⟨P, R, hsp, hkw⟩ := hk.keyOk_of_mem hw
    rw [List.nil_append] at hkw
    exact ⟨P, R, hsp, hkw.1 hs.1⟩
  · have hk := frame_storeKeysOk (sv := .nein [Nat.toU256 0x5a6bcfda, Nat.toU256 0x48c89491,
      Nat.toU256 0x6276cbbe, Nat.toU256 0xf3cd914c, Nat.toU256 0x234266d7, Nat.toU256 0x7e87ce7d,
      Nat.toU256 0x52759651]) npAnn_ok npRevert_ok npTail_ok hcode hpc hstops hst0
      (by
        simp only [poolSelWords, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnp
        simp only [SVal.Matches, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hnp.2.1, hu, hnp.1, hnp.2.2.1, hnp.2.2.2.1, hnp.2.2.2.2.1, hnp.2.2.2.2.2⟩) t
    obtain ⟨P, R, hsp, hkw⟩ := hk.keyOk_of_mem hw
    rw [List.nil_append] at hkw
    exact ⟨P, R, hsp, hkw.1 hs.1⟩

/-- **No store outside the pool entries writes a pool's state.** On the spine of a stopping
PoolManager frame whose selector is none of the pool entries', no `SSTORE` key is a word of a
pool's base record or of a record in one of its lanes, when the byte strings the frame's spine
hashes, that record's preimage and the pool's base preimage are hash-separated. -/
theorem manager_sstore_ne_poolWord {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = []) (hnp : selectorOf r ∉ poolSelWords)
    (t : Frame.Run r (.exit (.ok ex))) {L : List Bytes}
    (hsub : ∀ x ∈ (Frame.Run.spine t).filterMap (fun y => hashedAt? (bare y)), x ∈ L)
    (hap : V4.Proof.PreApart L) {key : V4.PoolKey} (hbase : V4.poolPre key ∈ L) {x : Bytes}
    (hx : x ∈ L)
    (shape : x = V4.poolPre key ∨ ∃ a l, a.length = 32 ∧ l < 8 ∧ x = mapPre a (hashSlot (V4.poolPre key) l)) :
    ∀ w ∈ Frame.Run.spine t, IsSStoreNode w → ∀ j ∈ slotOffsets, (SStoreKey w).toNat ≠ hashSlot x j := by
  intro w hw hs j hj
  obtain ⟨P, R, hsp, v, hv, hm⟩ := manager_frame_npKeysOk hcode hpc hstops hst0 hnp t w hw hs
  refine noPoolS_ne_poolWord hv hm (fun y hy => hsub y ?_) hap hbase hx shape hj
  rw [mem_flatMap_nodePre] at hy
  obtain ⟨z, hz, hyz⟩ := List.mem_filterMap.mp hy
  exact List.mem_filterMap.mpr ⟨z, by rw [hsp]; exact List.mem_append_left _ hz, hyz⟩

/-! ## `donate` stores to its own pool -/

private theorem add_toU256_zero' (x : U256) : x + Nat.toU256 0 = x := U256.add_zero x

private theorem donate_poolBytes (k : V4.PoolKey) :
    (keccakBytes k.idPre + Nat.toU256 0).toBytes ++ (Nat.toU256 6).toBytes = V4.poolPre k := by
  rw [add_toU256_zero']
  unfold V4.poolPre V4.PoolKey.id mapPre
  rw [show wordOf 6 = (Nat.toU256 6).toBytes from rfl,
    show keccakN k.idPre = (keccakBytes k.idPre).toNat from rfl, wordOf_toNat]

private theorem donate_liftBase (k : V4.PoolKey) :
    liftBase k = keccakTwoWords (keccakBytes k.idPre + Nat.toU256 0) (Nat.toU256 6) + Nat.toU256 0 := by
  rw [add_toU256_zero', add_toU256_zero']
  unfold liftBase poolSlot poolId
  rw [encode160_ofV4]
  rfl

/-- Every store on a stopping `donate` spine meets a predicate of the accepted keys and hashes. -/
theorem donate_spine_slotPredicate {P : List Bytes → Nat → Prop}
    {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = [])
    (hsel : Blanc.Chain.calldataSelector r.context.calldata = Blanc.V4.selDonate)
    (conv : ∀ {H : List Bytes} {v : SVal} {w : U256},
      (V4.calldataKey r.context.calldata 0).idPre ∈ H → okS v = true →
      v.Matches (keccakBytes (V4.calldataKey r.context.calldata 0).idPre) H w → P H w.toNat)
    (t : Frame.Run r (.exit (.ok ex))) :
    SpineHist (swapSlotOb P) [] ⟨r, .ok ex, t⟩ := by
  obtain ⟨f, hf, hsp⟩ := lift_sound_spine cert_check (cert_law _) hcode hpc hstops t
  rw [show cert.prog[0]? = some t_0000_c0 from rfl] at hf
  obtain ⟨rfl⟩ := Option.some.inj hf
  have hs := calldataWord_shr_of_selector (hsel.trans selDonate_eq) (by decide)
  have hsel' : Nat.toU256 0x234266d7 = Bytes.toU256 [0x23, 0x42, 0x66, 0xd7] := by decide
  rw [hsel'] at hs
  refine (manager_dispatch_spine (index := 213) (fuel := 31) hs (by decide) (by decide +kernel)
    hsp rfl hst0 (Memory.byteEq_refl _) ?_).spineHist
  intro nd g hg hsp hc hst hm
  rw [show cert.prog[213]? = some t_26fc_c213 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  have hfp : (((r.state.memory).write 0x40 (Bytes.toU256 [0xa0]).toBytes).wordAt 0x40) =
      Nat.toU256 0xa0 := by rw [Memory.wordAt_write_self]; decide
  refine donate_entry_decode hsp hc hst hm hfp fun nd M len off hs hc hst hm hi => ?_
  refine donate_entry_hashes hs hc hst hm hi fun nx M' hs hc hst _ _ => ?_
  let k := V4.calldataKey r.context.calldata 0
  have hpool : V4.poolPre k ∈ [] ++ [k.idPre] ++ [V4.poolPre k] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hid : k.idPre ∈ [] ++ [k.idPre] ++ [V4.poolPre k] :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hk : StoreKeysOk (keccakBytes k.idPre) ([] ++ [k.idPre] ++ [V4.poolPre k]) okS okT nx :=
    SFunc.RunSpine.keys_of_tree donateAnn_ok hs donateTail_ok
      ⟨⟨_, [], (hst.trans (List.append_nil _).symm),
        .cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial
          (.cons ⟨_, _, rfl, rfl, by rw [donate_poolBytes]; exact hpool, donate_liftBase k⟩
          (.cons (U256.add_zero _).symm (.cons trivial .nil)))))))⟩, trivial, trivial⟩
      (fun _ h => by cases h)
  exact ⟨[], fun _ => histOk_of_slotKeys conv hid hk,
    fun _ h => by cases h⟩

/-- **Every `SSTORE` on a stopping PoolManager `donate` frame writes a slot of its calldata pool**
(its base record) or an accrued fee word, against the strings hashed before it. -/
theorem donate_spine_slots {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = [])
    (hsel : Blanc.Chain.calldataSelector r.context.calldata = Blanc.V4.selDonate)
    (t : Frame.Run r (.exit (.ok ex))) :
    SpineHist (swapSlotOb fun H k => V4.Proof.PoolStoreSlot H (V4.calldataKey r.context.calldata 0) k)
      [] ⟨r, .ok ex, t⟩ :=
  donate_spine_slotPredicate hcode hpc hstops hst0 hsel
    (fun _ hv hm => okS_poolStoreSlot hv hm) t

/-- A stopping donation's stores miss every tracked tick's packed gross/net word. -/
theorem donate_spine_avoids_tickGross {r : Frame.Running} {ex : Frame.Exit}
    (codeEq : r.context.code = code) (pc : r.pc = 0) (stops : Stops ex) (stack : r.state.stack = [])
    (selector : calldataSelector r.context.calldata = V4.selDonate)
    (t : Frame.Run r (.exit (.ok ex))) {T : List Bytes} (apart : V4.Proof.PreApart T)
    (included : ∀ b ∈ (Frame.Run.spine t).filterMap (fun y => hashedAt? (bare y)), b ∈ T)
    {key : V4.PoolKey} {tick : Int} (pool : V4.poolPre key ∈ T) (listed : V4.tickPre key tick ∈ T) :
    ∀ w ∈ Frame.Run.spine t, IsSStoreNode w → (SStoreKey w).toNat ≠ hashSlot (V4.tickPre key tick) 0 := by
  have stores := donate_spine_slotPredicate
    (P := fun H slot => (∀ b ∈ H, b ∈ T) → slot ≠ hashSlot (V4.tickPre key tick) 0)
    codeEq pc stops stack selector
    (fun _ accepted matched subset => okS_avoids_tickGross accepted matched apart subset pool listed) t
  intro w member store
  obtain ⟨j, _, atStore⟩ := stores.mem member
  refine (atStore.1 store) fun b hashed => included b ?_
  rw [List.nil_append] at hashed
  obtain ⟨node, earlier, yields⟩ := List.mem_filterMap.mp hashed
  exact List.mem_filterMap.mpr ⟨node, List.mem_of_mem_take earlier, yields⟩

end Blanc.Lift.UniswapV4.PoolManager

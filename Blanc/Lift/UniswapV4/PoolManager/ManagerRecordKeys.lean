import Blanc.Lift.UniswapV4.PoolManager.ManagerKeys
import Blanc.Uniswap.V4.Proof.StoreOrigin
import Blanc.Uniswap.V4.Proof.Solvency

/-!
# Outside `modifyLiquidity`, no `SSTORE` key is a position record word

The store-key checker's annotations for every selector but `modifyLiquidity`'s
(`KeyAnn/CheckManager.lean`: `mgrAnn`, and `unlockAnn` for `unlock`) are checked here against a
finer `SSTORE` key test than `attrS`: a plain slot, or a mapping hash at a record offset below 8
whose **mapping base is not a positions lane**, that is, whose second hashed word is a plain slot
or a record word at an offset other than 6 (`recS`). The kernel decides the same annotation data
under the finer test (`mgrRec_ok`, `unlockRec_ok`).

Under hash separation of the frame's hashed strings with a position's record preimage and its
pool's base preimage, such a key is never a word of that position's record
(`recS_ne_position`): its hashed pair would be the record preimage, whose second word is the
pool's lane-6 word, which is neither a plain slot nor a record word at another offset.
`manager_sstore_ne_position` states it for every store on the spine of a stopping manager frame
whose selector is not `modifyLiquidity`'s.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.Keys SwapKeys Blanc.Chain

namespace SwapKeys

/-- A mapping base that is not a pool's positions lane: a plain slot, or a record word at an
offset below 8 other than 6. -/
def notLaneSix : SVal → Bool
  | .const v => decide (v.toNat < 7)
  | .hash _ _ e => decide (e.toNat < 8) && decide (e.toNat ≠ 6)
  | _ => false

/-- `SSTORE` keys: a plain slot, or a mapping hash at a record offset below 8 based off a
positions lane. -/
def recS : SVal → Bool
  | .const v => decide (v.toNat < 7)
  | .hash _ b d => decide (d.toNat < 8) && notLaneSix b
  | _ => false

theorem mgrRec_ok : entriesK cert.prog cert.entries mgrAnn recS (attrT false) = true := by
  decide +kernel

theorem mgrRecRevert_ok :
    checkK cert.entries mgrAnn recS (attrT false) ⟨[.top], .top, .top⟩ t_000f_c0 = true := by
  decide +kernel

theorem mgrRecTail_ok : checkK cert.entries mgrAnn recS (attrT false) mgrStart dispatchTail = true := by
  decide +kernel

theorem unlockRec_ok : entriesK cert.prog cert.entries unlockAnn recS (attrT true) = true := by
  decide +kernel

theorem unlockRecRevert_ok :
    checkK cert.entries unlockAnn recS (attrT true) ⟨[.top], .top, .top⟩ t_000f_c0 = true := by
  decide +kernel

theorem unlockRecTail_ok :
    checkK cert.entries unlockAnn recS (attrT true) unlockStart dispatchTail = true := by
  decide +kernel

end SwapKeys

/-- The checked store keys, under `recS`, of a stopping PoolManager frame whose selector is not
`modifyLiquidity`'s. -/
theorem manager_frame_recKeysOk {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = []) (hml : selectorOf r ≠ Nat.toU256 0x5a6bcfda)
    (t : Frame.Run r (.exit (.ok ex))) :
    StoreKeysOk 0 [] recS (attrT true) ⟨r, .ok ex, t⟩ := by
  by_cases hu : selectorOf r = Nat.toU256 0x48c89491
  · exact frame_storeKeysOk unlockRec_ok unlockRecRevert_ok unlockRecTail_ok hcode hpc hstops hst0 hu t
  · have hk := frame_storeKeysOk (sv := .nein [Nat.toU256 0x5a6bcfda, Nat.toU256 0x48c89491])
      mgrRec_ok mgrRecRevert_ok mgrRecTail_ok hcode hpc hstops hst0
      (by simp only [SVal.Matches, List.mem_cons, List.not_mem_nil, or_false, not_or];
          exact ⟨hml, hu⟩) t
    intro P w L hsp
    have h := hk P w L hsp
    exact ⟨h.1, fun ht => (h.2 ht).elim fun v ⟨hv, hm⟩ => ⟨v, attrT_lock hv, hm⟩⟩

/-- The record preimage of a position, as the mapping preimage of its packed key's hash at its
pool's lane-6 word. -/
theorem positionPre_mapPre (p : V4.Pos) :
    V4.positionPre p = mapPre (wordOf p.key32) (hashSlot (V4.poolPre p.key) 6) := by
  rw [V4.positionPre, V4.Proof.poolBase_add]

/-- A base `notLaneSix` accepts is not a listed pool's lane-6 word, under separation. -/
theorem notLaneSix_ne {y : U256} {H L : List Bytes} {b : SVal} (hb : notLaneSix b = true)
    (hm : b.Matches 0 H y) (hH : ∀ x ∈ H, x ∈ L) (hap : V4.Proof.PreApart L) {base : Bytes}
    (hbase : base ∈ L) : y.toNat ≠ hashSlot base 6 := by
  have six : (6 : Nat) ∈ slotOffsets := V4.Proof.mem_slotOffsets (by decide)
  cases b with
  | const c =>
    simp only [SVal.Matches] at hm
    subst hm
    simp only [notLaneSix, decide_eq_true_eq] at hb
    exact fun he => hap.2 base hbase 6 six y.toNat hb he.symm
  | hash a b' e =>
    simp only [notLaneSix, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨x, hx, hy⟩ := hash_toNat hm
    intro he
    have h := hap.1 x (hH x hx) base hbase e.toNat (V4.Proof.mem_slotOffsets hb.1) 6 six
      (hy.symm.trans he)
    exact hb.2 h.2
  | _ => cases hb

/-- **A key `recS` accepts is not a word of a listed position's record**, when the strings it may
hash, the record preimage and the pool's base preimage are hash-separated. -/
theorem recS_ne_position {w : U256} {H L : List Bytes} {v : SVal} (hv : recS v = true)
    (hm : v.Matches 0 H w) (hH : ∀ x ∈ H, x ∈ L) (hap : V4.Proof.PreApart L) {p : V4.Pos}
    (hpos : V4.positionPre p ∈ L) (hbase : V4.poolPre p.key ∈ L) {j : Nat} (hj : j ∈ slotOffsets) :
    w.toNat ≠ hashSlot (V4.positionPre p) j := by
  cases v with
  | const c =>
    simp only [SVal.Matches] at hm
    subst hm
    simp only [recS, decide_eq_true_eq] at hv
    exact fun he => hap.2 _ hpos j hj w.toNat hv he.symm
  | hash a b d =>
    simp only [recS, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨x, y, -, hb, hmem, rfl⟩ := hm
    intro he
    have key : (keccakTwoWords x y + d).toNat = hashSlot (mapPre x.toBytes y.toNat) d.toNat := by
      rw [hashSlot_mapPre x y d.toNat (U256.toNat_lt d), toU256_toNat]
    replace he := key.symm.trans he
    have hx : mapPre x.toBytes y.toNat ∈ L := hH _ (by rw [mapPre, wordOf_toNat]; exact hmem)
    have h := (hap.1 _ hx _ hpos d.toNat (V4.Proof.mem_slotOffsets hv.1) j hj he).1
    rw [positionPre_mapPre] at h
    have hy := V4.Proof.mapPre_base_eq (U256.length_toBytes x) (U256.length_toBytes _)
      (U256.toNat_lt y) (V4.Proof.hashSlot_lt _ _) h
    exact notLaneSix_ne hv.2 hb hH hap hbase hy
  | _ => cases hv

/-- **No store outside `modifyLiquidity` writes a position's record.** On the spine of a stopping
PoolManager frame whose selector is not `modifyLiquidity`'s, no `SSTORE` key is a word of the
record of a position `p`, when the byte strings the frame's spine hashes, `p`'s record preimage,
its pool's base preimage and the transient constants are hash-separated. -/
theorem manager_sstore_ne_position {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = []) (hml : selectorOf r ≠ Nat.toU256 0x5a6bcfda)
    (t : Frame.Run r (.exit (.ok ex))) {L : List Bytes}
    (hsub : ∀ x ∈ (Frame.Run.spine t).filterMap (fun y => hashedAt? (bare y)), x ∈ L)
    (hap : V4.Proof.PreApart L) {p : V4.Pos} (hpos : V4.positionPre p ∈ L)
    (hbase : V4.poolPre p.key ∈ L) :
    ∀ w ∈ Frame.Run.spine t, IsSStoreNode w → ∀ j ∈ slotOffsets,
      (SStoreKey w).toNat ≠ hashSlot (V4.positionPre p) j := by
  have hk := manager_frame_recKeysOk hcode hpc hstops hst0 hml t
  intro w hw hs j hj
  obtain ⟨P, R, hsp, hkw⟩ := hk.keyOk_of_mem hw
  obtain ⟨v, hv, hm⟩ := hkw.1 hs.1
  refine recS_ne_position hv hm (fun x hx => hsub x ?_) hap hpos hbase hj
  rw [List.nil_append, mem_flatMap_nodePre] at hx
  obtain ⟨y, hy, hxy⟩ := List.mem_filterMap.mp hx
  exact List.mem_filterMap.mpr ⟨y, by
    change Frame.Run.spine t = _ at hsp
    rw [hsp]; exact List.mem_append_left _ hy, hxy⟩

end Blanc.Lift.UniswapV4.PoolManager

import Blanc.Lift.UniswapV4.PoolManager.ManagerRecordKeys
import Blanc.Lift.UniswapV4.PoolManager.KeyWidth
import Blanc.Lift.UniswapV4.PoolManager.SwapStoreSlots
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityEntry
import Blanc.Uniswap.V4.Proof.PoolSlotsApart
import Blanc.Uniswap.V4.Proof.SegmentDispatch
import Blanc.Lift.UniswapV4.PoolManager.PoolStoreKeys
import Blanc.Lift.UniswapV4.PoolManager.InitializeSpine
import Blanc.Lift.UniswapV4.PoolManager.FeeConfigSpine
import Blanc.Uniswap.V4.Proof.F7ExactStatement
import Blanc.Lift.UniswapV4.PoolManager.PositionWriteSliceH

/-!
# F2: v4 position and pool integrity, at the manager's level (internal)

Goal `blanc-uniswap-line-v1`, outcome F2, in the form about writes the user confirmed on
2026-11-26 (D12, question 4). A **store** is a step of a manager frame that executes an `SSTORE`
to the manager's own storage: a node `w` on the frame's own spine (`Frame.Run.spine F.run`, the
frame's own steps, not a call nested in it) with `IsSStoreNode w`, and the key it writes
(`SStoreKey w`), whether or not the store changes the word. The statements quantify over those
steps, not over a list delivered beside them (appendix J10).

* (a) `PositionStoresOwned`: every store to a word of a position's record is made by a frame whose
  call is `modifyLiquidity` naming that position: its caller is the position's owner, and its
  calldata names the position's pool key, range and salt (`liquidityPos F = p`).
* (b) `PoolStoresNamed`: every store to any other word of a pool's state (a word of its base
  record, of a tick record, of a bitmap word) is made by a frame whose selector is one of the
  pool entries (`poolSelectors`) and whose calldata key has that pool's id.

**The hash premise** is a finite `PreApart` over the strings the frame's own steps hash
(`frameHashes F`, a sublist of the history's `spanPre` for any span covering the frame), the
preimages of the records the frame's call names when it is a liquidity call (`namedPre F`: its
position's `readPre`, by the source's layout, as functions of owner, range, salt and key), and the
preimages of the words the statement reads (the position's `readPre`, or the pool word's own
preimage with its pool's base and id). It says no more than that the words the history and the
written key touch do not collide. A manager with a wrong slot calculation still fails (a) under it.

**Proof.** For every selector but `modifyLiquidity`'s, the store-key checker's annotations,
decided under the finer key test `recS`, give every key as a mapping word whose base is not a
positions lane (`manager_sstore_ne_position`). For `modifyLiquidity`, slice 1's per-store
attribution in the hashed-prefix kit (`modifyLiquidity_spine_stores_hashed`,
`PositionWriteSliceH.lean`) names the caller's position record, its two tick records, a bitmap
word of its pool whose preimage the frame hashed (`flipTick` hashes the word just before storing
to it), or its pool's liquidity word (`liquidity_store_slotH`); under the premise each of those is
either the position named or apart from it. For (b), `swap`'s and `donate`'s
stores are typed by the store-key checker (`swap_spine_slots`, `donate_spine_slots`:
`PoolStoreSlot` of their own pool, preimages hashed), `initialize`'s and the two fee setters' by
their spine walks (the one store is the calldata pool's base word, its preimage hashed),
`modifyLiquidity`'s by the hashed slice 1, and no store of any other selector is a pool word
(`manager_sstore_ne_poolWord`, the checker's `npAnn` under `noPoolS`). The theorems are
`positionStoresOwned` and `poolStoresNamed`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-! ## The statement -/

/-- `modifyLiquidity(PoolKey,ModifyLiquidityParams,bytes)`. -/
def selModifyLiquidity : Nat :=
  selector ("modifyLiquidity(" ++ keySig ++ ",(int24,int24,int256,bytes32),bytes)")

theorem selModifyLiquidity_eq : selModifyLiquidity = 0x5a6bcfda := by decide +kernel

/-- The entries that name a pool by its key: `initialize`, `modifyLiquidity`, `swap`, `donate`,
`setProtocolFee`, `updateDynamicLPFee`. -/
def poolSelectors : List Nat :=
  [selector ("initialize(" ++ keySig ++ ",uint160)"), selModifyLiquidity, selSwap, selDonate,
    selector ("setProtocolFee(" ++ keySig ++ ",uint24)"), selector ("updateDynamicLPFee(" ++ keySig ++ ",uint24)")]

/-- The byte strings the frame's own steps hash. -/
def frameHashes (F : Frame.Run.Node) : List Bytes :=
  (Frame.Run.spine F.run).filterMap fun y => hashedAt? (bare y)

/-- The preimages of the records the frame's call names: a liquidity call's position's. -/
def namedPre (F : Frame.Run.Node) : List Bytes :=
  if calldataSelector F.start.context.calldata = selModifyLiquidity then (liquidityPos F).readPre else []

/-- **F2 (a) at a frame**: every store of the frame's own steps to a word of the record of a
position `p` is made by `p`'s owner's own `modifyLiquidity` naming `p`. -/
def PositionStoresOwnedAt (F : Frame.Run.Node) : Prop :=
  ∀ (p : Pos) (j : Nat) (w : Frame.Run.Node), w ∈ Frame.Run.spine F.run → IsSStoreNode w → j < 3 →
    (SStoreKey w).toNat = hashSlot (positionPre p) j →
    PreApart (frameHashes F ++ namedPre F ++ p.readPre) →
    calldataSelector F.start.context.calldata = selModifyLiquidity ∧ liquidityPos F = p

/-- **F2 (a)**, for every finished frame of the manager. -/
def PositionStoresOwned : Prop :=
  ∀ F : Frame.Run.Node, ManagerFrame F → Frame.rawFinished F.exit = true → FrameSized F →
    PositionStoresOwnedAt F

/-- The preimage of a word of a pool's state other than its positions: its base record, a tick
record, a bitmap word. -/
inductive PoolStatePre (key : PoolKey) : Bytes → Prop where
  | base : PoolStatePre key (poolPre key)
  | tick (t : Int) : PoolStatePre key (tickPre key t)
  | bitmap (pos : Int) : PoolStatePre key (bitmapPre key pos)

/-- **F2 (b) at a frame**: every store of the frame's own steps to a word of a pool's state other
than its positions is made by an entry whose key names that pool. -/
def PoolStoresNamedAt (F : Frame.Run.Node) : Prop :=
  ∀ (key : PoolKey) (x : Bytes) (j : Nat) (w : Frame.Run.Node), w ∈ Frame.Run.spine F.run →
    IsSStoreNode w → PoolStatePre key x → j < 8 → (SStoreKey w).toNat = hashSlot x j →
    PreApart (frameHashes F ++ namedPre F ++ [x, poolPre key, key.idPre]) →
    calldataSelector F.start.context.calldata ∈ poolSelectors ∧ (frameKey F).id = key.id

/-- **F2 (b)**, for every finished frame of the manager. -/
def PoolStoresNamed : Prop :=
  ∀ F : Frame.Run.Node, ManagerFrame F → Frame.rawFinished F.exit = true → FrameSized F →
    PoolStoresNamedAt F

/-! ## Preimage facts -/

/-- A pool lane's record preimage: the mapping preimage of an index word at the pool's lane word. -/
theorem tickPre_lane (k : PoolKey) (t : Int) : tickPre k t = mapPre (intWord t) (hashSlot (poolPre k) 4) := by
  rw [tickPre, poolBase_add]

theorem bitmapPre_lane (k : PoolKey) (w : Int) :
    bitmapPre k w = mapPre (intWord w) (hashSlot (poolPre k) 5) := by
  rw [bitmapPre, poolBase_add]

theorem intWord_length (t : Int) : (intWord t).length = 32 := U256.length_toBytes _

theorem wordOf_length (n : Nat) : (wordOf n).length = 32 := U256.length_toBytes _

/-- Two lane preimages of listed pools are equal only on the same lane of the same pool. -/
theorem lane_eq {P : List Bytes} (apart : PreApart P) {k k' : PoolKey} (hk : poolPre k ∈ P)
    (hk' : poolPre k' ∈ P) {a a' : Bytes} (ha : a.length = 32) (ha' : a'.length = 32) {l l' : Nat}
    (hl : l < 8) (hl' : l' < 8)
    (h : mapPre a (hashSlot (poolPre k) l) = mapPre a' (hashSlot (poolPre k') l')) :
    poolPre k = poolPre k' ∧ l = l' := by
  have hb := mapPre_base_eq ha ha' (hashSlot_lt _ _) (hashSlot_lt _ _) h
  exact apart.1 _ hk _ hk' l (mem_slotOffsets hl) l' (mem_slotOffsets hl') hb

/-- A lane preimage of a listed pool is no pool's base preimage. -/
theorem lane_ne_poolPre {P : List Bytes} (apart : PreApart P) {k : PoolKey} (hk : poolPre k ∈ P)
    {a : Bytes} (ha : a.length = 32) {l : Nat} (hl : l < 8) (k' : PoolKey) :
    mapPre a (hashSlot (poolPre k) l) ≠ poolPre k' := by
  intro h
  rw [poolPre] at h
  have hb := mapPre_base_eq ha (wordOf_length _) (hashSlot_lt _ _) (by decide) h
  exact apart.2 _ hk l (mem_slotOffsets hl) 6 (by decide) hb

/-- A position's packed key determines its owner, range and salt. -/
theorem Pos.keyPre_inj {p q : Pos} (h : p.keyPre = q.keyPre) :
    p.owner = q.owner ∧ p.lo = q.lo ∧ p.hi = q.hi ∧ p.salt = q.salt := by
  unfold Pos.keyPre at h
  have len : ∀ x : U256, ∀ n, (x.toBytes.drop n).length = 32 - n := fun x n => by
    rw [List.length_drop, U256.length_toBytes]
  obtain ⟨h1, hsalt⟩ := List.append_inj h (by simp only [List.length_append, addrWord, wordOf, len])
  obtain ⟨h2, hup⟩ := List.append_inj h1 (by simp only [List.length_append, addrWord, wordOf, len])
  obtain ⟨hown, hlo⟩ := List.append_inj h2 (by simp only [addrWord, len])
  have tick : ∀ {t t' : TickIndex},
      (wordOf (Blanc.CL.wrapU 24 t)).drop 29 = (wordOf (Blanc.CL.wrapU 24 t')).drop 29 → t = t' := by
    intro t t' e
    have lt : ∀ t : Int, (Blanc.CL.wrapU 24 t).toU256.toNat < 2 ^ (8 * (32 - 29)) := fun t => by
      rw [U256.toNat_toU256_of_lt (Nat.lt_trans (Blanc.CL.wrapU_lt 24 t) (by decide))]
      exact Blanc.CL.wrapU_lt 24 t
    have e' := congrArg U256.toNat (U256.eq_of_toBytes_drop (lt t) (lt t') e)
    rw [U256.toNat_toU256_of_lt (Nat.lt_trans (Blanc.CL.wrapU_lt 24 t) (by decide)),
      U256.toNat_toU256_of_lt (Nat.lt_trans (Blanc.CL.wrapU_lt 24 t') (by decide))] at e'
    have ht := t.2
    have ht' := t'.2
    unfold Blanc.CL.wrapU at e'
    unfold Blanc.CL.InI at ht ht'
    norm_num only at ht ht'
    exact Subtype.ext (by omega)
  refine ⟨?_, tick hlo, tick hup, ?_⟩
  · have e := U256.eq_of_toBytes_drop (n := 12) (by simpa only using Address.toU256_toNat_lt _)
      (by simpa only using Address.toU256_toNat_lt _) hown
    exact Address.toU256_inj e
  · have e := congrArg (fun b => (Bytes.toU256 b).toNat) hsalt
    simp only [wordOf, U256.toU256_toBytes, U256.toNat_toU256_of_lt (U256.toNat_lt _)] at e
    apply U256.toNat_inj
    exact e

/-- **Listed position records name one position**: two positions whose record preimages agree,
with their packed keys, pool bases and pool ids listed, are equal. -/
theorem pos_eq_of_positionPre {P : List Bytes} (apart : PreApart P) {p q : Pos}
    (hp : p.keyPre ∈ P) (hq : q.keyPre ∈ P) (hpb : poolPre p.key ∈ P) (hqb : poolPre q.key ∈ P)
    (hpi : p.key.idPre ∈ P) (hqi : q.key.idPre ∈ P) (h : positionPre p = positionPre q) : p = q := by
  have zero : (0 : Nat) ∈ slotOffsets := mem_slotOffsets (by decide)
  have he := congrArg (fun x => wordAt x 0) h
  simp only [positionPre, mapPre, wordOf, wordAt_toBytes_append, U256.toNat_toU256_of_lt (U256.toNat_lt _),
    keccakN, Pos.key32] at he
  have hkey : p.keyPre = q.keyPre := (apart.1 _ hp _ hq 0 zero 0 zero (by
    rw [hashSlot_zero_eq_keccakN, hashSlot_zero_eq_keccakN]; exact he)).1
  rw [positionPre_mapPre, positionPre_mapPre] at h
  have hb := (lane_eq apart hpb hqb (wordOf_length _) (wordOf_length _) (by decide) (by decide) h).1
  have hid := poolPre_id_eq hb
  unfold PoolKey.id at hid
  have hidPre : p.key.idPre = q.key.idPre := (apart.1 _ hpi _ hqi 0 zero 0 zero (by
    rw [hashSlot_zero_eq_keccakN, hashSlot_zero_eq_keccakN]; exact hid)).1
  have hk := poolKey_idPre_inj hidPre
  obtain ⟨ho, hl, hu, hs⟩ := Pos.keyPre_inj hkey
  rcases p with ⟨_, _, _, _, _⟩
  rcases q with ⟨_, _, _, _, _⟩
  simp only at hk ho hl hu hs
  subst hk ho hl hu hs
  rfl

/-! ## The frame's spine -/

theorem frameHashes_take {F : Frame.Run.Node} (j : Nat) :
    ∀ x ∈ ((Frame.Run.spine F.run).take j).filterMap (fun y => hashedAt? (bare y)), x ∈ frameHashes F := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := List.mem_filterMap.mp hx
  exact List.mem_filterMap.mpr ⟨y, List.mem_of_mem_take hy, hxy⟩

/-- A frame with `modifyLiquidity`'s selector: the dispatcher's selector word. -/
theorem managerSelectorWord_of_selector {ctx : CallContext} {n : Nat} (hn : n < 2 ^ 32)
    (h : calldataSelector ctx.calldata = n) : managerSelectorWord ctx = Nat.toU256 n := by
  apply U256.toNat_inj
  rw [managerSelectorWord_toNat, h, U256.toNat_toU256_of_lt (by omega)]

/-- A bitmap preimage of a statement key is the two words `wordPos ‖ base + 5`. -/
theorem bitmapPre_toInt (k : PoolKey) (wp : U256) :
    bitmapPre k wp.toInt = wp.toBytes ++ (liftBase k + 5).toBytes := by
  rw [bitmapPre, Blanc.Lift.UniswapV4.PoolManager.poolBase_add k (j := 5) (by decide), intWord_toInt, mapPre,
    wordOf, toU256_toNat]
  rfl

/-- The hashed slice 1 slots of an in-width key, over the statement's slots of its position. -/
def LiquiditySlotH (p : Pos) (H : List Bytes) (s : Nat) : Prop :=
  (∃ j < 3, s = hashSlot (positionPre p) j) ∨ (∃ j < 3, s = hashSlot (tickPre p.key p.lo) j) ∨
    (∃ j < 3, s = hashSlot (tickPre p.key p.hi) j) ∨
    (∃ pos : Int, s = hashSlot (bitmapPre p.key pos) 0 ∧ bitmapPre p.key pos ∈ H) ∨
    s = (poolBase p.key + 3) % 2 ^ 256

/-- The hashed slice 1 slots of an in-width lift key, read at the statement's widths. -/
theorem liquiditySlotH_of {key : Blanc.Lift.UniswapV4.PoolManager.PoolKey} (hw : key.InWidth) {owner : Address}
    {tickLower tickUpper salt slot : U256} {H : List Bytes}
    (h : ModifyLiquidityWriteSlotH (poolSlot (poolId key)) owner tickLower tickUpper salt H slot) :
    LiquiditySlotH (toPos key.toV4 owner tickLower tickUpper salt) H slot.toNat := by
  have hb : poolSlot (poolId key) = liftBase key.toV4 := by rw [liftBase, ofV4_toV4 hw]
  unfold ModifyLiquidityWriteSlotH at h
  rw [hb] at h
  rcases h with ⟨off, rfl⟩ | ⟨off, rfl⟩ | ⟨off, rfl⟩ | ⟨wp, rfl, hx⟩ | rfl
  · exact .inl ⟨off.val, off.isLt, positionWord_eq _ _ _ _ _ _⟩
  · exact .inr (.inl ⟨off.val, off.isLt, tickWord_eq _ _ _⟩)
  · exact .inr (.inr (.inl ⟨off.val, off.isLt, tickWord_eq _ _ _⟩))
  · refine .inr (.inr (.inr (.inl ⟨wp.toInt, tickBitmapSlot_eq _ _, ?_⟩)))
    show bitmapPre key.toV4 wp.toInt ∈ H
    rw [bitmapPre_toInt]
    exact hx
  · exact .inr (.inr (.inr (.inr (poolLiquiditySlot_eq _))))

/-- **Slice 1 on a finished liquidity frame, hashed**: every store of its own steps writes a word of
`liquidityPos F`'s record, of its two tick records, a bitmap word of its pool whose preimage the
frame hashed, or its pool's liquidity word. -/
theorem liquidity_store_slotH {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : calldataSelector F.start.context.calldata = selModifyLiquidity) {w : Frame.Run.Node}
    (hw : w ∈ Frame.Run.spine F.run) (hs : IsSStoreNode w) :
    LiquiditySlotH (liquidityPos F) (frameHashes F) (SStoreKey w).toNat := by
  have entry := managerSelectorWord_of_selector (by decide)
    (sel.trans selModifyLiquidity_eq)
  obtain ⟨_, hcall, _⟩ := manager_modifyLiquidity_input frame finished sized entry
  have hkey : V4.calldataKey F.start.context.calldata 0 = (liquidityInputKey F.start.context.calldata).toV4 :=
    calldataKey_eq_toV4 ⟨hcall.2.2.1, hcall.2.2.2.1, hcall.2.2.2.2.1, hcall.2.2.2.2.2.1, hcall.2.2.2.2.2.2.1⟩
  rcases F with ⟨r, out, t⟩
  rcases out with _ | ⟨o, st⟩ | _ | _ <;> simp only [Frame.rawFinished, Bool.false_eq_true] at finished
  have hcode := frame.code.trans code_eq_managerCode.symm
  have hstops : Stops (.finished o st) := trivial
  have hwid := modifyLiquidity_spine_inWidth hcode frame.entered.pc hstops frame.entered.stack hcall t w hw hs
  have h := modifyLiquidity_spine_stores_hashed hcode frame.entered.pc hstops frame.noStateGas
    frame.entered.stack hcall t w hw hs
  unfold liquidityPos frameKey
  rw [hkey]
  exact liquiditySlotH_of hwid h

/-! ## (a) -/

/-- The liquidity case of (a). -/
theorem positionStoresOwnedAt_liquidity {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : calldataSelector F.start.context.calldata = selModifyLiquidity) : PositionStoresOwnedAt F := by
  intro p j w hw hs hj heq apart
  refine ⟨sel, ?_⟩
  have named : namedPre F = (liquidityPos F).readPre := ite_eq_left sel
  rw [named] at apart
  let q := liquidityPos F
  have inQ : ∀ x ∈ q.readPre, x ∈ frameHashes F ++ q.readPre ++ p.readPre :=
    fun x hx => List.mem_append_left _ (List.mem_append_right _ hx)
  have inP : ∀ x ∈ p.readPre, x ∈ frameHashes F ++ q.readPre ++ p.readPre :=
    fun x hx => List.mem_append_right _ hx
  have rd : ∀ r : Pos, r.key.idPre ∈ r.readPre ∧ poolPre r.key ∈ r.readPre ∧ tickPre r.key r.lo ∈ r.readPre ∧
      tickPre r.key r.hi ∈ r.readPre ∧ r.keyPre ∈ r.readPre ∧ positionPre r ∈ r.readPre := fun r => by
    simp only [Pos.readPre, List.mem_cons, true_or, or_true, and_self]
  have pPos := inP _ (rd p).2.2.2.2.2
  have pBase := inP _ (rd p).2.1
  have qBase := inQ _ (rd q).2.1
  -- a listed preimage at the position's word is the position's record preimage
  have same {x : Bytes} (hx : x ∈ frameHashes F ++ q.readPre ++ p.readPre) {i : Nat} (hi : i < 8)
      (hk : (SStoreKey w).toNat = hashSlot x i) : x = positionPre p :=
    (apart.1 _ hx _ pPos i (mem_slotOffsets hi) j (mem_slotOffsets (by omega)) (hk.symm.trans heq)).1
  have notLane {x : Bytes} {k : PoolKey} (hk : poolPre k ∈ frameHashes F ++ q.readPre ++ p.readPre)
      {a : Bytes} (ha : a.length = 32) {l : Nat} (hl : l < 8) (hl6 : l ≠ 6) (hx : x = mapPre a (hashSlot (poolPre k) l))
      (e : x = positionPre p) : False := by
    rw [hx, positionPre_mapPre] at e
    exact hl6 (lane_eq apart hk pBase ha (wordOf_length _) hl (by decide) e).2
  rcases (liquidity_store_slotH frame finished sized sel hw hs : LiquiditySlotH q _ _) with
    ⟨i, hi, hk⟩ | ⟨i, hi, hk⟩ | ⟨i, hi, hk⟩ | ⟨pos', hk', hashed⟩ | hk
  · have e := same (inQ _ (rd q).2.2.2.2.2) (by omega) hk
    exact pos_eq_of_positionPre apart (inQ _ (rd q).2.2.2.2.1) (inP _ (rd p).2.2.2.2.1) qBase pBase
      (inQ _ (rd q).1) (inP _ (rd p).1) e
  · exact (notLane qBase (intWord_length _) (by decide) (by decide) (tickPre_lane _ _)
      (same (inQ _ (rd q).2.2.1) (by omega) hk)).elim
  · exact (notLane qBase (intWord_length _) (by decide) (by decide) (tickPre_lane _ _)
      (same (inQ _ (rd q).2.2.2.1) (by omega) hk)).elim
  · exact (notLane qBase (intWord_length _) (by decide) (by decide) (bitmapPre_lane _ _)
      (same (List.mem_append_left _ (List.mem_append_left _ hashed)) (by decide) hk')).elim
  · rw [poolBase_add] at hk
    have e := same qBase (by decide) hk
    rw [positionPre_mapPre] at e
    exact (lane_ne_poolPre apart pBase (wordOf_length _) (by decide) q.key e.symm).elim

/-- Every other selector's case of (a): no store of its own steps writes a position's record. -/
theorem positionStoresOwnedAt_other {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true)
    (sel : calldataSelector F.start.context.calldata ≠ selModifyLiquidity) : PositionStoresOwnedAt F := by
  intro p j w hw hs hj heq apart
  exfalso
  have hml : selectorOf F.start ≠ Nat.toU256 0x5a6bcfda := by
    intro h
    apply sel
    rw [selModifyLiquidity_eq]
    have h' := congrArg U256.toNat h
    rw [show selectorOf F.start = managerSelectorWord F.start.context from rfl, managerSelectorWord_toNat,
      U256.toNat_toU256_of_lt (by decide)] at h'
    exact h'
  have pPos : positionPre p ∈ frameHashes F ++ namedPre F ++ p.readPre :=
    List.mem_append_right _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have pBase : poolPre p.key ∈ frameHashes F ++ namedPre F ++ p.readPre :=
    List.mem_append_right _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  rcases F with ⟨r, out, t⟩
  rcases out with _ | ⟨o, s⟩ | _ | _ <;> simp only [Frame.rawFinished, Bool.false_eq_true] at finished
  exact manager_sstore_ne_position (frame.code.trans code_eq_managerCode.symm) frame.entered.pc
    (show Stops (.finished o s) from trivial) frame.entered.stack hml t
    (fun x hx => List.mem_append_left _ (List.mem_append_left _ hx)) apart pPos pBase w hw hs j
    (mem_slotOffsets (by omega)) heq

/-- **F2 (a)**: every store to a word of a position's record is its owner's own `modifyLiquidity`
naming it. -/
theorem positionStoresOwned : PositionStoresOwned := by
  intro F frame finished sized
  by_cases sel : calldataSelector F.start.context.calldata = selModifyLiquidity
  · exact positionStoresOwnedAt_liquidity frame finished sized sel
  · exact positionStoresOwnedAt_other frame finished sel

/-! ## (b) -/

/-- A pool-state preimage is the pool's base preimage or a lane preimage on lane 4 or 5. -/
theorem PoolStatePre.shape {key : PoolKey} {x : Bytes} (h : PoolStatePre key x) :
    x = poolPre key ∨ ∃ a l, a.length = 32 ∧ l < 8 ∧ l ≠ 6 ∧ x = mapPre a (hashSlot (poolPre key) l) := by
  cases h with
  | base => exact Or.inl rfl
  | tick t => exact Or.inr ⟨_, 4, intWord_length t, by decide, by decide, tickPre_lane _ _⟩
  | bitmap w => exact Or.inr ⟨_, 5, intWord_length w, by decide, by decide, bitmapPre_lane _ _⟩

/-- The pool-state preimage equal to a listed pool's base preimage names that pool. -/
theorem PoolStatePre.id_of_poolPre {P : List Bytes} (apart : PreApart P) {key k : PoolKey} {x : Bytes}
    (h : PoolStatePre key x) (hkey : poolPre key ∈ P) (e : x = poolPre k) : k.id = key.id := by
  rcases h.shape with rfl | ⟨a, l, ha, hl, -, rfl⟩
  · exact (poolPre_id_eq e).symm
  · exact (lane_ne_poolPre apart hkey ha hl k e).elim

/-- The pool-state preimage equal to a lane preimage of a listed pool on lane 4 or 5 names it. -/
theorem PoolStatePre.id_of_lane {P : List Bytes} (apart : PreApart P) {key k : PoolKey} {x : Bytes}
    (h : PoolStatePre key x) (hkey : poolPre key ∈ P) (hk : poolPre k ∈ P) {a : Bytes} (ha : a.length = 32)
    {l : Nat} (hl : l < 8) (e : x = mapPre a (hashSlot (poolPre k) l)) : k.id = key.id := by
  rcases h.shape with rfl | ⟨a', l', ha', hl', -, rfl⟩
  · exact (lane_ne_poolPre apart hk ha hl key e.symm).elim
  · exact poolPre_id_eq (lane_eq apart hk hkey ha ha' hl hl' e.symm).1

/-- No pool-state preimage is a listed pool's position record preimage. -/
theorem PoolStatePre.ne_position {P : List Bytes} (apart : PreApart P) {key : PoolKey} {x : Bytes}
    (h : PoolStatePre key x) (hkey : poolPre key ∈ P) {q : Pos} (hq : poolPre q.key ∈ P)
    (e : x = positionPre q) : False := by
  rw [positionPre_mapPre] at e
  rcases h.shape with rfl | ⟨a, l, ha, hl, hl6, rfl⟩
  · exact lane_ne_poolPre apart hq (wordOf_length _) (by decide) key e.symm
  · exact hl6 (lane_eq apart hkey hq ha (wordOf_length _) hl (by decide) e).2

/-- The liquidity case of (b). -/
theorem poolStoresNamedAt_liquidity {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : calldataSelector F.start.context.calldata = selModifyLiquidity) : PoolStoresNamedAt F := by
  intro key x j w hw hs hx hj heq apart
  refine ⟨by rw [sel]; simp only [poolSelectors, List.mem_cons, true_or, or_true], ?_⟩
  have named : namedPre F = (liquidityPos F).readPre := ite_eq_left sel
  rw [named] at apart
  let q := liquidityPos F
  let T := frameHashes F ++ q.readPre ++ [x, poolPre key, key.idPre]
  have inQ : ∀ y ∈ q.readPre, y ∈ T := fun y hy => List.mem_append_left _ (List.mem_append_right _ hy)
  have xT : x ∈ T := List.mem_append_right _ (by simp only [List.mem_cons, true_or])
  have keyT : poolPre key ∈ T := List.mem_append_right _ (by simp only [List.mem_cons, true_or, or_true])
  have qBase : poolPre q.key ∈ T := inQ _ (by simp only [q, Pos.readPre, List.mem_cons, true_or, or_true])
  have same {y : Bytes} (hy : y ∈ T) {i : Nat} (hi : i < 8) (hk : (SStoreKey w).toNat = hashSlot y i) : y = x :=
    (apart.1 _ hy _ xT i (mem_slotOffsets hi) j (mem_slotOffsets hj) (hk.symm.trans heq)).1
  have hq : q.key = frameKey F := rfl
  rcases (liquidity_store_slotH frame finished sized sel hw hs : LiquiditySlotH q _ _) with
    ⟨i, hi, hk⟩ | ⟨i, hi, hk⟩ | ⟨i, hi, hk⟩ | ⟨pos', hk', hashed⟩ | hk
  · exact (hx.ne_position apart keyT qBase (same (inQ _ (by
      simp only [q, Pos.readPre, List.mem_cons, true_or, or_true])) (by omega) hk).symm).elim
  · rw [← hq]
    exact hx.id_of_lane apart keyT qBase (intWord_length _) (by decide)
      ((same (inQ _ (by simp only [q, Pos.readPre, List.mem_cons, true_or, or_true])) (by omega) hk).symm.trans
        (tickPre_lane _ _))
  · rw [← hq]
    exact hx.id_of_lane apart keyT qBase (intWord_length _) (by decide)
      ((same (inQ _ (by simp only [q, Pos.readPre, List.mem_cons, true_or, or_true])) (by omega) hk).symm.trans
        (tickPre_lane _ _))
  · exact hx.id_of_lane apart keyT (hq ▸ qBase) (intWord_length _) (by decide)
      ((same (List.mem_append_left _ (List.mem_append_left _ hashed)) (by decide) hk').symm.trans
        (bitmapPre_lane _ _))
  · rw [poolBase_add] at hk
    rw [← hq]
    exact hx.id_of_poolPre apart keyT (same qBase (by decide) hk).symm

/-- The selector words of `poolSelectors`. -/
theorem poolSelectors_eq :
    poolSelectors = [0x6276cbbe, 0x5a6bcfda, 0xf3cd914c, 0x234266d7, 0x7e87ce7d, 0x52759651] := by
  decide +kernel

/-- (b) for a pool entry whose every store is a `PoolStoreSlot` of its own pool against the
frame's hashes. -/
theorem poolStoresNamedAt_of_slots {F : Frame.Run.Node}
    (sel : calldataSelector F.start.context.calldata ∈ poolSelectors)
    (slots : ∀ w ∈ Frame.Run.spine F.run, IsSStoreNode w →
      PoolStoreSlot (frameHashes F) (frameKey F) (SStoreKey w).toNat) : PoolStoresNamedAt F := by
  intro key x j w hw hs hx hj heq apart
  refine ⟨sel, ?_⟩
  let T := frameHashes F ++ namedPre F ++ [x, poolPre key, key.idPre]
  have xT : x ∈ T := List.mem_append_right _ (by simp only [List.mem_cons, true_or])
  have keyT : poolPre key ∈ T := List.mem_append_right _ (by simp only [List.mem_cons, true_or, or_true])
  have hT : ∀ y ∈ frameHashes F, y ∈ T := fun y hy => List.mem_append_left _ (List.mem_append_left _ hy)
  have same {y : Bytes} (hy : y ∈ T) {i : Nat} (hi : i ∈ slotOffsets) (hk : (SStoreKey w).toNat = hashSlot y i) :
      y = x :=
    (apart.1 _ hy _ xT i hi j (mem_slotOffsets hj) (hk.symm.trans heq)).1
  have slot := slots w hw hs
  generalize hk : (SStoreKey w).toNat = k at slot heq
  cases slot with
  | base i off seen => exact hx.id_of_poolPre apart keyT (same (hT _ seen) (mem_slotOffsets off) hk).symm
  | lane lane lower upper idx width base seen i off =>
    exact hx.id_of_lane apart keyT (hT _ base) width (by omega)
      (same (hT _ seen) (mem_slotOffsets off) hk).symm
  | fees c seen =>
    have e := same (hT _ seen) (i := 0) (mem_slotOffsets (by decide)) hk
    exfalso
    rcases hx.shape with rfl | ⟨a, l, ha, hl, -, rfl⟩
    · have hb := mapPre_base_eq (U256.length_toBytes _) (wordOf_length _) (by decide) (by decide) e
      omega
    · have hb := mapPre_base_eq (U256.length_toBytes _) ha (by decide) (hashSlot_lt _ _) e
      exact apart.2 _ keyT l (mem_slotOffsets hl) 1 (by decide) hb.symm

/-- A slot predicate the frame's `swapSlotOb` spine history gives, at every store. -/
theorem slots_of_swapSlotOb {F : Frame.Run.Node}
    (hist : SpineHist (swapSlotOb fun H k => PoolStoreSlot H (frameKey F) k) [] F) :
    ∀ w ∈ Frame.Run.spine F.run, IsSStoreNode w →
      PoolStoreSlot (frameHashes F) (frameKey F) (SStoreKey w).toNat := by
  intro w hw hs
  obtain ⟨i, _, hAt⟩ := hist.mem hw
  have h := hAt.1 hs
  rw [List.nil_append] at h
  exact PoolStoreSlot.mono (frameHashes_take i) h

/-- A store whose key is the base word of the frame's pool, against hashes that list its base
preimage, is a `PoolStoreSlot`. -/
theorem slot_of_poolBase {F : Frame.Run.Node} {H : List Bytes} {w : Frame.Run.Node} (i : Nat)
    (sub : ∀ x ∈ H, x ∈ frameHashes F) (seen : poolPre (frameKey F) ∈ H)
    (hk : SStoreKey w = Nat.toU256 (poolBase (frameKey F))) :
    PoolStoreSlot (frameHashes F) (frameKey F) (SStoreKey w).toNat := by
  have _ := i
  rw [hk, U256.toNat_toU256_of_lt (show poolBase (frameKey F) < 2 ^ 256 from hashSlot_lt _ _)]
  exact .base 0 (by decide) (sub _ seen)

/-- The `swap` case of (b): its stores are words of its own pool or accrued fee words. -/
theorem poolStoresNamedAt_swap {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true)
    (sel : calldataSelector F.start.context.calldata = selSwap) : PoolStoresNamedAt F := by
  refine poolStoresNamedAt_of_slots (by rw [sel]; simp only [poolSelectors, List.mem_cons, true_or, or_true]) ?_
  have hsel' := calldataWord_shr_of_selector (sel.trans selSwap_eq) (by decide)
  rcases F with ⟨r, out, t⟩
  rcases out with _ | ⟨o, s⟩ | _ | _ <;> simp only [Frame.rawFinished, Bool.false_eq_true] at finished
  exact slots_of_swapSlotOb (swap_spine_slots (frame.code.trans code_eq_managerCode.symm) frame.entered.pc
    (show Stops (.finished o s) from trivial) frame.entered.stack hsel' (fun _ hv hm => okS_poolStoreSlot hv hm) t)

/-- The `donate` case of (b): its stores are words of its own pool. -/
theorem poolStoresNamedAt_donate {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true)
    (sel : calldataSelector F.start.context.calldata = selDonate) : PoolStoresNamedAt F := by
  refine poolStoresNamedAt_of_slots (by rw [sel]; simp only [poolSelectors, List.mem_cons, true_or, or_true]) ?_
  rcases F with ⟨r, out, t⟩
  rcases out with _ | ⟨o, s⟩ | _ | _ <;> simp only [Frame.rawFinished, Bool.false_eq_true] at finished
  exact slots_of_swapSlotOb (donate_spine_slots (frame.code.trans code_eq_managerCode.symm) frame.entered.pc
    (show Stops (.finished o s) from trivial) frame.entered.stack sel t)

/-- The `initialize` case of (b): its one store is its own pool's base word. -/
theorem poolStoresNamedAt_initialize {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true)
    (sel : calldataSelector F.start.context.calldata = selInitialize) : PoolStoresNamedAt F := by
  refine poolStoresNamedAt_of_slots (by
    rw [sel, selInitialize_eq, poolSelectors_eq]; simp only [List.mem_cons, true_or]) ?_
  rcases F with ⟨r, out, t⟩
  rcases out with _ | ⟨o, s⟩ | _ | _ <;> simp only [Frame.rawFinished, Bool.false_eq_true] at finished
  have hist := initialize_spineHist frame.code frame.entered (beq_iff_eq.mp frame.runsAs) frame.noStateGas
    rfl (show Stops (.finished o s) from trivial) sel
  intro w hw hs
  obtain ⟨i, _, hAt⟩ := hist.mem hw
  obtain ⟨hH, hk, -⟩ := hAt.1 hs
  rw [List.nil_append] at hH
  exact slot_of_poolBase i (frameHashes_take i) (by rw [hH]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)) hk

/-- The case of (b) for the two pool fee setters: their one store is their own pool's base
word. -/
theorem poolStoresNamedAt_feeConfig {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true)
    (sel : calldataSelector F.start.context.calldata = selSetProtocolFee ∨
      calldataSelector F.start.context.calldata = selUpdateDynamicLPFee) : PoolStoresNamedAt F := by
  refine poolStoresNamedAt_of_slots (by
    rcases sel with sel | sel
    · rw [sel, selSetProtocolFee_eq, poolSelectors_eq]; simp only [List.mem_cons, true_or, or_true]
    · rw [sel, selUpdateDynamicLPFee_eq, poolSelectors_eq]; simp only [List.mem_cons, true_or, or_true]) ?_
  rcases F with ⟨r, out, t⟩
  rcases out with _ | ⟨o, s⟩ | _ | _ <;> simp only [Frame.rawFinished, Bool.false_eq_true] at finished
  intro w hw hs
  rcases sel with sel | sel
  · obtain ⟨i, _, hAt⟩ := (setProtocolFee_spineHist frame.code frame.entered (beq_iff_eq.mp frame.runsAs)
      rfl (show Stops (.finished o s) from trivial) sel).mem hw
    obtain ⟨hH, hk, -⟩ := hAt.1 hs
    rw [List.nil_append] at hH
    exact slot_of_poolBase i (frameHashes_take i) (by rw [hH]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)) hk
  · obtain ⟨i, _, hAt⟩ := (updateDynamicLPFee_spineHist frame.code frame.entered (beq_iff_eq.mp frame.runsAs)
      rfl (show Stops (.finished o s) from trivial) sel).mem hw
    obtain ⟨hH, hk, -⟩ := hAt.1 hs
    rw [List.nil_append] at hH
    exact slot_of_poolBase i (frameHashes_take i) (by rw [hH]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)) hk

/-- The case of (b) for every selector that names no pool: none of its stores is a pool word. -/
theorem poolStoresNamedAt_other {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true)
    (sel : calldataSelector F.start.context.calldata ∉ poolSelectors) : PoolStoresNamedAt F := by
  intro key x j w hw hs hx hj heq apart
  exfalso
  have hnp : selectorOf F.start ∉ poolSelWords := by
    intro h
    apply sel
    have h' : (selectorOf F.start).toNat ∈ poolSelWords.map U256.toNat := List.mem_map_of_mem h
    rw [show selectorOf F.start = managerSelectorWord F.start.context from rfl, managerSelectorWord_toNat] at h'
    have words : poolSelWords.map U256.toNat =
        [0x6276cbbe, 0x5a6bcfda, 0xf3cd914c, 0x234266d7, 0x7e87ce7d, 0x52759651] := by decide
    rw [poolSelectors_eq, ← words]
    exact h'
  let L := frameHashes F ++ namedPre F ++ [x, poolPre key, key.idPre]
  have xL : x ∈ L := List.mem_append_right _ (by simp only [List.mem_cons, true_or])
  have keyL : poolPre key ∈ L := List.mem_append_right _ (by simp only [List.mem_cons, true_or, or_true])
  have shape : x = poolPre key ∨ ∃ a l, a.length = 32 ∧ l < 8 ∧ x = mapPre a (hashSlot (poolPre key) l) := by
    rcases hx.shape with h | ⟨a, l, ha, hl, -, h⟩
    · exact .inl h
    · exact .inr ⟨a, l, ha, hl, h⟩
  rcases F with ⟨r, out, t⟩
  rcases out with _ | ⟨o, s⟩ | _ | _ <;> simp only [Frame.rawFinished, Bool.false_eq_true] at finished
  exact manager_sstore_ne_poolWord (frame.code.trans code_eq_managerCode.symm) frame.entered.pc
    (show Stops (.finished o s) from trivial) frame.entered.stack hnp t
    (fun y hy => List.mem_append_left _ (List.mem_append_left _ hy)) apart keyL xL shape w hw hs j
    (mem_slotOffsets hj) heq

/-- **F2 (b)**: every store to a word of a pool's state other than its positions is made by a pool
entry naming that pool. -/
theorem poolStoresNamed : PoolStoresNamed := by
  intro F frame finished sized
  by_cases other : calldataSelector F.start.context.calldata ∈ poolSelectors
  · rw [poolSelectors_eq] at other
    simp only [List.mem_cons, List.not_mem_nil, or_false] at other
    rcases other with h | h | h | h | h | h
    · exact poolStoresNamedAt_initialize frame finished (h.trans selInitialize_eq.symm)
    · exact poolStoresNamedAt_liquidity frame finished sized (h.trans selModifyLiquidity_eq.symm)
    · exact poolStoresNamedAt_swap frame finished (h.trans selSwap_eq.symm)
    · exact poolStoresNamedAt_donate frame finished (h.trans selDonate_eq.symm)
    · exact poolStoresNamedAt_feeConfig frame finished (.inl (h.trans selSetProtocolFee_eq.symm))
    · exact poolStoresNamedAt_feeConfig frame finished (.inr (h.trans selUpdateDynamicLPFee_eq.symm))
  · exact poolStoresNamedAt_other frame finished other

end Blanc.V4.Proof

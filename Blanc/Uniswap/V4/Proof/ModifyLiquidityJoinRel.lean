import Blanc.Uniswap.V4.Proof.ModifyLiquidityGhost
import Blanc.Uniswap.V4.Proof.SegmentModifyLiquidity
import Blanc.Uniswap.V4.Proof.SwapFrame

/-!
# `modifyLiquidity`'s body, from the walk to the delta join

What the refinement `LiquidityJoinAt.refinesOn` and the ghost step `modifyLiquidity_relOn` take as
hypotheses, read off the walk (`LiquidityJoinAt`):

* the listed preimages: the pool's base, both ticks (`manager_modifyLiquidity_tick_lookup`,
  `manager_modifyLiquidity_ticks_written`), the position's mapping pair
  (`PositionRecordAt.slotHashed`) and each flipped bitmap word (`TicksWrittenAt.lowerHashed`,
  `upperHashed`), all on the frame's quiet prefix and so in `segPreN F m`;
* the model key of the caller's position (`liquidityKeyOf`);
* the body's write set (`LiquidityJoinAt.keeps`): every key the body may write is a word of one of
  the pool's records, so every other listed pool, every claim, every accrued fee word and every
  price keeps its stored words, and every written key is a typed store address (`StoreOrigin`);
* the two `int128` casts of the joined delta (`LiquidityJoinAt.casts`).

`modifyLiquidityRefines_of_apart` packages them as `ModifyLiquidityRefines`, under one premise the
walk cannot give: no other key of the model's key type names the record of the caller's position
(`PositionRecordApart`). See its docstring.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

/-! ## Preimages as bytes -/

/-- The position's record preimage is the mapping pair the position walk hashes. -/
theorem positionPre_toPos_eq (k : PoolKey) (owner : Address) (lo up salt : U256) :
    positionPre (toPos k owner lo up salt) = (positionKey owner lo up salt).toBytes ++ (liftBase k + 6).toBytes := by
  rw [positionPre, show (toPos k owner lo up salt).key = k from rfl,
    Blanc.Lift.UniswapV4.PoolManager.poolBase_add k (by decide), ← positionKey_eq k, mapPre, wordOf_toNat,
    wordOf_toNat]
  rfl

/-- A bitmap word's preimage is the mapping pair `flipTick` hashes. -/
theorem bitmapPre_word_eq (k : PoolKey) (w : U256) :
    bitmapPre k w.toInt = w.toBytes ++ (liftBase k + 5).toBytes := by
  rw [bitmapPre, Blanc.Lift.UniswapV4.PoolManager.poolBase_add k (by decide), intWord_toInt, mapPre, wordOf_toNat]
  rfl

/-! ## The model key of the caller's position -/

/-- The model key of the position `(owner, lo, hi, salt)`, the ticks read at `int24`. -/
def liquidityKeyOf (owner : Address) (lo hi salt : U256) : Blanc.CL.Model.V4KeyW :=
  ⟨⟨owner.toU256.toNat, (tickOf lo).val, (tickOf hi).val, salt.toNat⟩,
    Address.toU256_toNat_lt owner, (tickOf lo).property, (tickOf hi).property, U256.toNat_lt salt⟩

theorem posOf_liquidityKeyOf (key : PoolKey) (owner : Address) (lo hi salt : U256) :
    posOf key (liquidityKeyOf owner lo hi salt) = toPos key owner lo hi salt := by
  have owner' : owner.toU256.toNat.toU256.toAddress = owner := by
    rw [toU256_toNat]
    exact toAddress_toU256 owner
  have salt' : salt.toNat.toU256 = salt := toU256_toNat salt
  change (⟨key, owner.toU256.toNat.toU256.toAddress, tickOf lo, tickOf hi, salt.toNat.toU256⟩ : Pos) =
    ⟨key, owner, tickOf lo, tickOf hi, salt⟩
  rw [owner', salt']

/-! ## The joined delta's casts -/

/-- The two checked `int128` sums the body casts right after the delta join. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.LiquidityJoinAt.casts {F ne nf nj m : Frame.Run.Node}
    {pool : PoolKey} {p : ModifyLiquidityParams} {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (J : LiquidityJoinAt F ne nf nj pool p off len liq c0 c1 x y z pd Wf Wc)
    (ahead : m ∈ Frame.Run.spine nj.run) (bound : (IsCallNode m || IsFinishNode m) = true) :
    Blanc.CL.toInt128 (liquiditySum0 pd c0 c1).toInt = some (liquiditySum0 pd c0 c1).toInt ∧
      Blanc.CL.toInt128 (liquiditySum1 pd c0 c1).toInt = some (liquiditySum1 pd c0 c1).toInt := by
  let M := nj.start.state.memory
  have free : M.wordAt 0x40 = Nat.toU256 0x300 := by
    rw [Memory.wordAt_eq_of_agreeOn_off (J.memory 0x300) (by decide) (by decide),
      Memory.wordAt_eq_of_agreeOn_off J.record.memory (by decide) (by decide)]
    exact J.record.entry.free
  have walk : SwapInputWalk nj m (Blanc.CL.toInt128 (liquiditySum0 pd c0 c1).toInt = some (liquiditySum0 pd c0 c1).toInt ∧
      Blanc.CL.toInt128 (liquiditySum1 pd c0 c1).toInt = some (liquiditySum1 pd c0 c1).toInt) nj none := by
    refine liquidity_delta_toAfter J.run J.context J.stack (Memory.ByteEq.refl M) rfl free ?_
    intro nx N hs hc hst hm agree hw cast0 cast1 _ _ _ _
    exact ⟨cast0, cast1⟩
  exact walk (.refl nj) List.suffix_rfl ahead bound

/-! ## The body's write set -/

/-- The principal amounts' world frame: at most the pool's liquidity word moves. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.AmountsAt.keeps {a : Address} {base lo up d pd : U256} {W W' : World}
    (h : AmountsAt a base lo up d pd W W') : WorldKeeps a [base + 3] W W' := by
  unfold AmountsAt at h
  dsimp only at h
  rcases h with ⟨-, -, e⟩ | ⟨-, ⟨-, e, -⟩ | ⟨-, -, _, _, _, _, _, -, -, -, -, -, -, -, -, keeps, -⟩ | ⟨-, -, e, -⟩⟩
  · exact WorldKeeps.of_eq e
  · exact WorldKeeps.of_eq e
  · exact keeps
  · exact WorldKeeps.of_eq e

/-- What the body writes up to the delta join: the position's record and both tick records
(`TailWrites`), the tick records and the flipped bitmap words (`AllQ`), and the pool's liquidity
word. -/
def JoinWrites (key : PoolKey) (caller : Address) (p : ModifyLiquidityParams) (x : Bytes) (j : Nat) : Prop :=
  TailWrites key caller p x j ∨ AllQ key p x j ∨ (x = poolPre key ∧ j = 3)

/-- **The body's world frame, from the entry to the delta join.** The keys the body may write,
each, for any list holding the records' preimages, a word of a listed record of the pool. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.LiquidityJoinAt.footprint {F ne nf nj : Frame.Run.Node}
    {key : PoolKey} {p : ModifyLiquidityParams} {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (J : LiquidityJoinAt F ne nf nj key p off len liq c0 c1 x y z pd Wf Wc) :
    ∃ ks, WorldKeeps manager ks F.start.state.world nj.start.state.world ∧
      ∀ T : List Bytes, poolPre key ∈ T → tickPre key p.tickLower.toInt ∈ T → tickPre key p.tickUpper.toInt ∈ T →
        positionPre (toPos key F.start.context.caller p.tickLower p.tickUpper p.salt) ∈ T →
        (p.liquidityDelta ≠ 0 → ∀ nU gross net grossU netU Wi W2 W3,
          TicksWrittenAt F nU ne key p gross net grossU netU off len Wi W2 W3 →
          (lowerFlag F key p gross ≠ 0 → bitmapPre key
              (flipWordPos p.tickLower ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt 0x240))).toInt ∈ T) ∧
          (upperFlag nU key p grossU ≠ 0 → bitmapPre key
              (flipWordPos p.tickUpper ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt 0x240))).toInt ∈ T)) →
        ∀ k ∈ ks, HashedBy T (JoinWrites key F.start.context.caller p) k := by
  have clearKeeps : WorldKeeps manager
      ([keccakBytes (tickPre key p.tickLower.toInt), keccakBytes (tickPre key p.tickLower.toInt) + 1,
        keccakBytes (tickPre key p.tickLower.toInt) + 2] ++
      [keccakBytes (tickPre key p.tickUpper.toInt), keccakBytes (tickPre key p.tickUpper.toInt) + 1,
        keccakBytes (tickPre key p.tickUpper.toInt) + 2]) Wf Wc := by
    by_cases neg : p.liquidityDelta.toInt < 0
    · have zero : p.liquidityDelta ≠ 0 := fun h => by
        have := (toInt_eq_zero_iff _).mp h
        omega
      obtain ⟨_, _, _, _, _, _, _, _, _, clr⟩ := J.written zero
      obtain ⟨Wl, cl, cu⟩ := clr neg
      refine (cl.keeps.widen fun x hx => ?_).append (cu.keeps.widen fun x hx => ?_)
      · split at hx
        · exact absurd hx List.not_mem_nil
        · exact hx
      · split at hx
        · exact absurd hx List.not_mem_nil
        · exact hx
    · rw [J.kept neg]; exact WorldKeeps.refl _ _ _
  have toWc : WorldKeeps manager (tailKeys key F.start.context.caller p) ne.start.state.world Wc :=
    J.record.liquidity.keeps.append (J.fees.2.2.2.2.1.append clearKeeps)
  by_cases zero : p.liquidityDelta = 0
  · refine ⟨[] ++ (tailKeys key F.start.context.caller p ++ [liftBase key + 3]),
      (WorldKeeps.of_eq (J.zeroWorld zero)).append (toWc.append J.amounts.keeps), ?_⟩
    intro T base lowSeen upSeen posSeen _
    refine hashedBy_append hashedBy_nil (hashedBy_append (fun k hk => ?_) (fun k hk => ?_))
    · exact (tailKeys_hashed key _ p posSeen lowSeen upSeen k hk).mono fun _ _ q => Or.inl q
    · exact (liquidityKey_hashed key base k hk).mono fun _ _ q => Or.inr (Or.inr q)
  · obtain ⟨nU, gross, net, grossU, netU, Wi, W2, W3, tw, -⟩ := J.written zero
    refine ⟨_ ++ (tailKeys key F.start.context.caller p ++ [liftBase key + 3]),
      tw.keeps.append (toWc.append J.amounts.keeps), ?_⟩
    intro T base lowSeen upSeen posSeen bitmaps
    obtain ⟨bmL, bmU⟩ := bitmaps zero _ _ _ _ _ _ _ _ tw
    refine hashedBy_append (fun k hk => ?_) (hashedBy_append (fun k hk => ?_) (fun k hk => ?_))
    · exact (ticksWrittenKeys_hashed key p bmL bmU lowSeen upSeen k hk).mono fun _ _ q => Or.inr (Or.inl q)
    · exact (tailKeys_hashed key _ p posSeen lowSeen upSeen k hk).mono fun _ _ q => Or.inl q
    · exact (liquidityKey_hashed key base k hk).mono fun _ _ q => Or.inr (Or.inr q)

/-- A written record is the pool's base (its liquidity word) or a record of one of the pool's lanes
(ticks `4`, bitmap `5`, positions `6`), at a word below `3`. -/
theorem JoinWrites.shape {key : PoolKey} {caller : Address} {p : ModifyLiquidityParams} {x : Bytes} {j : Nat}
    (h : JoinWrites key caller p x j) :
    (x = poolPre key ∧ j = 3) ∨ (∃ lane, 4 ≤ lane ∧ lane ≤ 6 ∧ wordAt x 1 = hashSlot (poolPre key) lane) ∧ j < 3 := by
  unfold JoinWrites TailWrites AllQ at h
  rcases h with (⟨rfl, hj⟩ | ⟨rfl | rfl, hj⟩) | (⟨rfl | rfl, hj⟩ | ⟨⟨w, rfl⟩, rfl⟩) | h
  · exact Or.inr ⟨⟨6, by decide, le_refl _, preBase_positionPre _⟩, hj⟩
  · exact Or.inr ⟨⟨4, le_refl _, by decide, preBase_tickPre key _⟩, hj⟩
  · exact Or.inr ⟨⟨4, le_refl _, by decide, preBase_tickPre key _⟩, hj⟩
  · exact Or.inr ⟨⟨4, le_refl _, by decide, preBase_tickPre key _⟩, hj⟩
  · exact Or.inr ⟨⟨4, le_refl _, by decide, preBase_tickPre key _⟩, hj⟩
  · exact Or.inr ⟨⟨5, by decide, by decide, preBase_bitmapPre key w⟩, by decide⟩
  · exact Or.inl h

/-- A written record is not `y` when `y` is not the pool's base and lies in no lane of the pool. -/
theorem JoinWrites.ne {key : PoolKey} {caller : Address} {p : ModifyLiquidityParams} {x y : Bytes} {j : Nat}
    (h : JoinWrites key caller p x j) (pool : y ≠ poolPre key)
    (lanes : ∀ lane, 4 ≤ lane → lane ≤ 6 → wordAt y 1 ≠ hashSlot (poolPre key) lane) : x ≠ y := by
  rcases h.shape with ⟨rfl, -⟩ | ⟨⟨lane, lo, hi, e⟩, -⟩
  · exact fun e => pool e.symm
  · rintro rfl
    exact lanes lane lo hi e

section Apart

variable {T : List Bytes} (apart : PreApart (T ++ constantPres)) {key : PoolKey}

include apart in
/-- No lane of a listed pool is a plain slot. -/
theorem lane_ne_plain (base : poolPre key ∈ T) {lane : Nat} (hi : lane ≤ 6) {n : Nat} (small : n < plainSlots) :
    hashSlot (poolPre key) lane ≠ n :=
  apart.2 _ (List.mem_append_left _ base) lane (mem_slotOffsets (by omega)) n small

include apart in
/-- A record in a lane of another listed pool is apart from the pool's records. -/
theorem laneRecord_apart (base : poolPre key ∈ T) {k' : PoolKey} (base' : poolPre k' ∈ T)
    (ne : poolPre k' ≠ poolPre key) {y : Bytes} {lane' : Nat} (hl : lane' < 8)
    (hy : wordAt y 1 = hashSlot (poolPre k') lane') :
    y ≠ poolPre key ∧ ∀ lane, 4 ≤ lane → lane ≤ 6 → wordAt y 1 ≠ hashSlot (poolPre key) lane := by
  refine ⟨fun e => ?_, fun lane _ hi => ?_⟩
  · rw [e, preBase_poolPre] at hy
    exact apart.2 _ (List.mem_append_left _ base') lane' (mem_slotOffsets hl) 6 (by decide) hy.symm
  · rw [hy]
    exact hashSlot_ne_of_preApart apart (List.mem_append_left _ base') (List.mem_append_left _ base)
      (mem_slotOffsets hl) (mem_slotOffsets (by omega)) (Or.inl ne)

include apart in
/-- No written record is the base of a listed pool at its first word. -/
theorem JoinWrites.price (base : poolPre key ∈ T) {caller : Address} {p : ModifyLiquidityParams} {k' : PoolKey}
    {x : Bytes} {j : Nat} (h : JoinWrites key caller p x j) : x ≠ poolPre k' ∨ j ≠ 0 := by
  rcases h.shape with ⟨-, rfl⟩ | ⟨⟨lane, -, hi, e⟩, -⟩
  · exact Or.inr (by decide)
  · refine Or.inl fun same => ?_
    rw [same, preBase_poolPre] at e
    exact lane_ne_plain apart base hi (by decide) e.symm

include apart in
/-- No written record is another listed pool's record. -/
theorem JoinWrites.otherPool (base : poolPre key ∈ T) {caller : Address} {p : ModifyLiquidityParams}
    {k' : PoolKey} (base' : poolPre k' ∈ T) (ne : poolPre k' ≠ poolPre key) {x y : Bytes} {j : Nat}
    (h : JoinWrites key caller p x j)
    (hy : y = poolPre k' ∨ ∃ lane', lane' < 8 ∧ wordAt y 1 = hashSlot (poolPre k') lane') : x ≠ y := by
  rcases hy with rfl | ⟨lane', hl, hy⟩
  · refine h.ne ne fun lane _ hi e => ?_
    rw [preBase_poolPre] at e
    exact lane_ne_plain apart base hi (by decide) e.symm
  · obtain ⟨pool, lanes⟩ := laneRecord_apart apart base base' ne hl hy
    exact h.ne pool lanes

include apart in
/-- No written record is a listed holder's claim. -/
theorem JoinWrites.claim (base : poolPre key ∈ T) {caller : Address} {p : ModifyLiquidityParams}
    {h c : Address} (inner : claimInnerPre h ∈ T) {x : Bytes} {j : Nat} (w : JoinWrites key caller p x j) :
    x ≠ claimOuterPre h c := by
  refine w.ne (fun e => ?_) fun lane lo hi e => ?_
  · have b := preBase_claimOuterPre h c
    rw [e, preBase_poolPre] at b
    exact apart.2 _ (List.mem_append_left _ inner) 0 (mem_slotOffsets (by decide)) 6 (by decide) b.symm
  · rw [preBase_claimOuterPre] at e
    exact hashSlot_ne_of_preApart apart (List.mem_append_left _ inner) (List.mem_append_left _ base)
      (mem_slotOffsets (by decide)) (mem_slotOffsets (by omega)) (Or.inr (by omega)) e

include apart in
/-- No written record is an accrued fee word. -/
theorem JoinWrites.fees (base : poolPre key ∈ T) {caller : Address} {p : ModifyLiquidityParams}
    {c : Address} {x : Bytes} {j : Nat} (w : JoinWrites key caller p x j) : x ≠ feesPre c := by
  refine w.ne (fun e => ?_) fun lane _ hi e => ?_
  · have b := preBase_feesPre c
    rw [e, preBase_poolPre] at b
    cases b
  · rw [preBase_feesPre] at e
    exact lane_ne_plain apart base hi (by decide) e.symm

end Apart

/-- A lane record of a listed pool has a store origin. -/
theorem storePreOrigin_lane {T : List Bytes} {key : PoolKey} (idSeen : key.idPre ∈ T) (base : poolPre key ∈ T)
    {lane : Nat} (lo : 4 ≤ lane) (hi : lane ≤ 6) (n : Nat) :
    StorePreOrigin T (mapPre (wordOf n) ((poolBase key + lane) % 2 ^ 256)) := by
  rw [Blanc.V4.Proof.poolBase_add]
  exact .mapping n.toU256 _ (.poolLane key.idPre lane lo hi idSeen base)

/-- Every written record has a store origin. -/
theorem JoinWrites.origin {T : List Bytes} {key : PoolKey} {caller : Address} {p : ModifyLiquidityParams}
    (idSeen : key.idPre ∈ T) (base : poolPre key ∈ T) {x : Bytes} {j : Nat} (h : JoinWrites key caller p x j) :
    StorePreOrigin T x ∧ j < 8 := by
  unfold JoinWrites TailWrites AllQ at h
  rcases h with (⟨rfl, hj⟩ | ⟨rfl | rfl, hj⟩) | (⟨rfl | rfl, hj⟩ | ⟨⟨w, rfl⟩, rfl⟩) | ⟨rfl, rfl⟩
  · exact ⟨storePreOrigin_lane idSeen base (lane := 6) (by decide) (by decide) _, by omega⟩
  · exact ⟨storePreOrigin_lane idSeen base (lane := 4) (by decide) (by decide) _, by omega⟩
  · exact ⟨storePreOrigin_lane idSeen base (lane := 4) (by decide) (by decide) _, by omega⟩
  · exact ⟨storePreOrigin_lane idSeen base (lane := 4) (by decide) (by decide) _, by omega⟩
  · exact ⟨storePreOrigin_lane idSeen base (lane := 4) (by decide) (by decide) _, by omega⟩
  · exact ⟨storePreOrigin_lane idSeen base (lane := 5) (by decide) (by decide) _, by decide⟩
  · exact ⟨StorePreOrigin.pool key.idPre idSeen, by decide⟩

/-! ## The flipped word's position -/

/-- A set flip's word position is the tick over the spacing over `256`. -/
theorem flipWordPos_toInt {flag base tick spacing : U256} {W W' : World} {sp : Int}
    (h : FlipAt manager flag base tick spacing W W') (f : flag ≠ 0)
    (hsp : ((Bytes.toU256 [2]).signextend spacing).toInt = sp) (one : 1 ≤ sp) (most : sp ≤ 32767)
    (low : -(2 : Int) ^ 23 ≤ tick.toInt) (high : tick.toInt < 2 ^ 23) :
    (flipWordPos tick spacing).toInt = tick.toInt / sp / 256 := by
  obtain ⟨w0, b0, hb, -, split, wordPos, -⟩ := flip_word hsp one most low high (h.2 f).1
  rw [wordPos, split, Int.mul_ediv_cancel _ (by omega)]
  omega

/-! ## The package -/

/-- **The caller's position record is named by its own model key only**, in the frame `F`: every
key of the model's key type whose record preimage is the caller's position's is the caller's key.

This is a premise the walk cannot give. `Refines` relates the masked store to the model pool at
every key of `V4KeyW` (`2^464` keys), and `poolStoreOn` reads a key's record whenever its 96-byte
record preimage `positionPre` is listed. That preimage holds the position key, a 256-bit hash of
the 58-byte packed key, so distinct keys share a record (pigeonhole), and the store change at the
caller's record moves the record of every such key while the model moves only the caller's.
`PreApart` separates hashes of listed preimages only, and the other keys' 58-byte preimages are not
listed. The walk does record the caller's 58-byte preimage on the frame's quiet prefix
(`PositionRecordAt.keyHashed`): masked by that preimage as well, the premise would follow from
`PreApart`. -/
def PositionRecordApart (F : Frame.Run.Node) : Prop :=
  ∀ k' : Blanc.CL.Model.V4KeyW, positionPre (posOf (frameKey F) k') =
      positionPre (toPos (frameKey F) F.start.context.caller (liquidityInputParams F.start.context.calldata).tickLower
        (liquidityInputParams F.start.context.calldata).tickUpper (liquidityInputParams F.start.context.calldata).salt) →
    k' = liquidityKeyOf F.start.context.caller (liquidityInputParams F.start.context.calldata).tickLower
      (liquidityInputParams F.start.context.calldata).tickUpper (liquidityInputParams F.start.context.calldata).salt

/-- The book's arithmetic: kept claims and fees and deltas, one pool's potential moved. -/
private theorem book_step (A F' F P' P D' D pend X Y : ℚ) (moved : P' = P + (X - Y)) (fee : F' = F)
    (dl : D' = D) (side : X - Y + pend ≤ 0) : A + F' + P' + D' + pend ≤ A + F + P + D := by
  rw [moved, fee, dl]
  linarith

/-- **The store refinement of `modifyLiquidity`'s body**, from the walk, under
`PositionRecordApart`. -/
theorem modifyLiquidityRefines_of_apart (recordApart : ∀ F, PositionRecordApart F) : ModifyLiquidityRefines := by
  intro F ne nf nj p off len liq c0 c1 x y z pd Wf Wc frame finished _ sized sel J
  obtain rfl := J.params
  obtain ⟨ks, wk, hks⟩ := J.footprint
  have transient : ∀ k, tload manager (nodeWorldN nj) k = tload manager (nodeWorldN F) k := fun k => by
    show tload manager nj.start.state.world k = tload manager F.start.state.world k
    unfold tload
    rw [wk.transient]
  refine ⟨transient, ?_⟩
  intro S m G finish ahead _ _ apart fresh parse rel
  have member := finish.1
  have bound := finish.2.1
  have seg {b : Bytes} (h : b ∈ segPreN F m) : b ∈ S ++ segPreN F m := List.mem_append_right _ h
  obtain ⟨_, idSeen, baseSeen, price, -⟩ := manager_modifyLiquidity_before frame finished sized sel member bound
  obtain ⟨-, -, -, cast, low, order, high, -⟩ :=
    manager_modifyLiquidity_position_withoutBefore frame finished sized sel member bound J.skip
  have fits := (Blanc.CL.toInt128_some cast).2
  have ck : Blanc.CL.checkTicks (liquidityInputParams F.start.context.calldata).tickLower.toInt
      (liquidityInputParams F.start.context.calldata).tickUpper.toInt := ⟨order, low, high⟩
  have pow23 : (2 : Int) ^ 23 = 8388608 := by decide
  obtain ⟨-, -, lowSeen, upZero, -⟩ := manager_modifyLiquidity_tick_lookup frame finished sized sel member bound J.skip
  have upSeen : tickPre (frameKey F) (liquidityInputParams F.start.context.calldata).tickUpper.toInt ∈
      S ++ segPreN F m := by
    by_cases zero : (liquidityInputParams F.start.context.calldata).liquidityDelta = 0
    · exact seg (upZero zero)
    · exact seg (manager_modifyLiquidity_ticks_written frame finished sized sel member bound J.skip zero).2.1
  have posSeen : positionPre (toPos (frameKey F) F.start.context.caller
      (liquidityInputParams F.start.context.calldata).tickLower (liquidityInputParams F.start.context.calldata).tickUpper
      (liquidityInputParams F.start.context.calldata).salt) ∈ S ++ segPreN F m := by
    rw [positionPre_toPos_eq]
    exact seg (J.record.slotHashed.mem_segPreN member bound)
  have hks' := hks (S ++ segPreN F m) (seg baseSeen) (seg lowSeen) upSeen posSeen
    (fun _ _ _ _ _ _ _ _ _ tw => ⟨fun f => by rw [bitmapPre_word_eq]; exact seg ((tw.lowerHashed f).mem_segPreN member bound),
      fun f => by rw [bitmapPre_word_eq]; exact seg ((tw.upperHashed f).mem_segPreN member bound)⟩)
  have kept {yb : Bytes} (hy : yb ∈ S ++ segPreN F m) {i : Nat} (hi : i < 8)
      (sep : ∀ x j, JoinWrites (frameKey F) F.start.context.caller (liquidityInputParams F.start.context.calldata) x j →
        x ≠ yb ∨ j ≠ i) :
      sload manager (nodeWorldN nj) (hashSlot yb i) = sload manager (nodeWorldN F) (hashSlot yb i) :=
    sload_kept_of_keeps apart wk hks' hy (mem_slotOffsets hi) sep
  obtain ⟨cast0, cast1⟩ := J.casts ahead bound
  have rel0 := extend_segment_book_of_words fresh parse rel (WordsEq.refl _)
  have listed : frameKey F ∈ poolKeysOf (S ++ segPreN F m) := mem_poolKeysOf_iff.mpr ⟨seg idSeen, seg baseSeen⟩
  have hk := posOf_liquidityKeyOf (frameKey F) F.start.context.caller (liquidityInputParams F.start.context.calldata).tickLower
    (liquidityInputParams F.start.context.calldata).tickUpper (liquidityInputParams F.start.context.calldata).salt
  have others : ∀ k' ∈ poolKeysOf (S ++ segPreN F m), k' ≠ frameKey F →
      poolStoreOn (S ++ segPreN F m) nj.start.state.world k' = poolStoreOn (S ++ segPreN F m) F.start.state.world k' := by
    intro k' hk' ne'
    obtain ⟨idK, poolK⟩ := mem_poolKeysOf_iff.mp hk'
    have poolNe : poolPre k' ≠ poolPre (frameKey F) := poolPre_ne_of_ne apart (seg idSeen) idK ne'
    have sepOf {yb : Bytes} (shape : yb = poolPre k' ∨ ∃ lane', lane' < 8 ∧ wordAt yb 1 = hashSlot (poolPre k') lane')
        {i : Nat} : ∀ x j, JoinWrites (frameKey F) F.start.context.caller (liquidityInputParams F.start.context.calldata) x j →
          x ≠ yb ∨ j ≠ i :=
      fun _ _ w => Or.inl (JoinWrites.otherPool apart (seg baseSeen) poolK poolNe w shape)
    exact poolStoreOn_eq_of_kept (fun hm j hj => kept hm hj (sepOf (Or.inl rfl)))
      (fun t hm j hj => kept hm hj (sepOf (Or.inr ⟨4, by decide, preBase_tickPre k' t⟩)))
      (fun pos hm => kept hm (by decide) (sepOf (Or.inr ⟨5, by decide, preBase_bitmapPre k' pos⟩)))
      (fun r hm j hj => kept hm hj (sepOf (Or.inr ⟨6, by decide, by rw [preBase_positionPre]; rfl⟩)))
  obtain ⟨G1, rel1, othersG, -, law, -, -⟩ := modifyLiquidity_relOn rel0.1 listed price
    (fun s I R => by
      have spEq : (frameKey F).tickSpacing.val = s.tickSpacing := R.spacingOn
      have one : 1 ≤ (frameKey F).tickSpacing.val := spEq ▸ I.1.spacing.1
      have most : (frameKey F).tickSpacing.val ≤ 32767 := spEq ▸ I.1.spacing.2
      refine J.refinesOn apart fits ck (seg baseSeen) (seg lowSeen) upSeen
        (fun _ nU _ _ _ _ _ _ _ tw => ?_) hk posSeen
        (fun k' e => recordApart F k' (e.trans (congrArg positionPre hk))) cast0 cast1 I R
      obtain ⟨clean, spacingWord⟩ := tw.spacing
      have sx : ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend
          (nU.start.state.memory.wordAt 0x240))).toInt = (frameKey F).tickSpacing.val := by
        rw [clean, clean]
        exact spacingWord
      refine ⟨fun f => ?_, fun f => ?_⟩
      · rw [← flipWordPos_toInt tw.lowerFlip f sx one most (by rw [pow23]; omega) (by rw [pow23]; omega),
          bitmapPre_word_eq]
        exact seg ((tw.lowerHashed f).mem_segPreN member bound)
      · rw [← flipWordPos_toInt tw.upperFlip f sx one most (by rw [pow23]; omega) (by rw [pow23]; omega),
          bitmapPre_word_eq]
        exact seg ((tw.upperHashed f).mem_segPreN member bound)) others
  refine ⟨G1, rel1, fun c => ?_, fun k lt free => ?_, fun key' base' nz => ?_⟩
  · rw [← rel0.2 c]
    have claims : ((claimHoldersOf (S ++ segPreN F m)).map fun h =>
        if claimOuterPre h c ∈ S ++ segPreN F m then (claimBalance (nodeWorldN nj) c h : ℚ) else 0) =
        (claimHoldersOf (S ++ segPreN F m)).map fun h =>
          if claimOuterPre h c ∈ S ++ segPreN F m then (claimBalance (nodeWorldN F) c h : ℚ) else 0 :=
      List.map_congr_left fun h holder => by
        by_cases outer : claimOuterPre h c ∈ S ++ segPreN F m
        · rw [ite_eq_left outer, ite_eq_left outer]
          unfold claimBalance
          rw [kept outer (by decide) fun _ _ w =>
            Or.inl (JoinWrites.claim apart (seg baseSeen) (mem_claimHoldersOf_iff.mp holder) w)]
        · rw [ite_eq_right outer, ite_eq_right outer]
    have fees : (if feesPre c ∈ S ++ segPreN F m then (protocolFeesAccrued (nodeWorldN nj) c : ℚ) else 0) =
        (if feesPre c ∈ S ++ segPreN F m then (protocolFeesAccrued (nodeWorldN F) c : ℚ) else 0) := by
      by_cases seen : feesPre c ∈ S ++ segPreN F m
      · rw [ite_eq_left seen, ite_eq_left seen]
        unfold protocolFeesAccrued
        rw [kept seen (by decide) fun _ _ w => Or.inl (JoinWrites.fees apart (seg baseSeen) w)]
      · rw [ite_eq_right seen, ite_eq_right seen]
    have deltas : ((deltaAccountsOf (S ++ segPreN F m) c).map fun a => (delta (nodeWorldN nj) a c : ℚ)) =
        (deltaAccountsOf (S ++ segPreN F m) c).map fun a => (delta (nodeWorldN F) a c : ℚ) :=
      List.map_congr_left fun a _ => by unfold delta; rw [transient]
    have pots := potentialSum_replace (T := S ++ segPreN F m) listed othersG
      (fun k s => match k.side c with | some i => s.potential i | none => 0)
    have h0 : balanceDeltaPart (liquidityJoinDelta pd c0 c1).toNat 0 = (liquiditySum0 pd c0 c1).toInt := by
      rw [← deltaHigh_toInt]
      exact feesDeltaWord_high _ (Blanc.CL.toInt128_some cast0).2
    have h1 : balanceDeltaPart (liquidityJoinDelta pd c0 c1).toNat 1 = (liquiditySum1 pd c0 c1).toInt := by
      rw [← deltaLow_toInt]
      exact feesDeltaWord_low _ (Blanc.CL.toInt128_some cast1).2
    have term : (match (frameKey F).side c with | some i => (G1 (frameKey F)).potential i | none => (0 : ℚ)) -
        (match (frameKey F).side c with | some i => (extendGhost S G (frameKey F)).potential i | none => 0) +
        deltaSide (frameKey F) (liquidityJoinDelta pd c0 c1) c ≤ 0 := by
      unfold deltaSide
      generalize (frameKey F).side c = o
      rcases o with _ | ⟨_ | _ | n, hn⟩
      · norm_num only
      · have l := law 0
        simp only [Blanc.CL.Model.Charge.protocol, Blanc.CL.Model.Charge.amount, ↓reduceIte, Nat.cast_zero,
          add_zero, Int.cast_neg] at l
        change (G1 (frameKey F)).potential 0 - (extendGhost S G (frameKey F)).potential 0 +
          (balanceDeltaPart (liquidityJoinDelta pd c0 c1).toNat 0 : ℚ) ≤ 0
        rw [h0]
        linarith
      · have l := law 1
        simp only [Blanc.CL.Model.Charge.protocol, Blanc.CL.Model.Charge.amount, show (1 : Fin 2) ≠ 0 by decide,
          ↓reduceIte, Nat.cast_zero, add_zero, Int.cast_neg] at l
        change (G1 (frameKey F)).potential 1 - (extendGhost S G (frameKey F)).potential 1 +
          (balanceDeltaPart (liquidityJoinDelta pd c0 c1).toNat 1 : ℚ) ≤ 0
        rw [h1]
        linarith
      · omega
    unfold book
    rw [claims]
    exact book_step _ _ _ _ _ _ _ _ _ _ pots fees (congrArg List.sum deltas) term
  · rw [sload_eq_sget, sload_eq_sget]
    by_cases mem : k.toU256 ∈ ks
    · obtain ⟨x, hx, j, -, w, e⟩ := hks' _ mem
      obtain ⟨origin, j8⟩ := JoinWrites.origin (seg idSeen) (seg baseSeen) w
      rw [U256.toNat_toU256_of_lt lt] at e
      exact absurd (Or.inr ⟨x, hx, j, j8, e, origin⟩) free
    · exact congrArg U256.toNat (wk.storage _ mem)
  · have keptP : slot0 (nodeWorldN nj) key' = slot0 (nodeWorldN F) key' :=
      kept base' (i := 0) (by decide) fun _ _ w => JoinWrites.price apart (seg baseSeen) w
    unfold sqrtPrice at nz ⊢
    rw [keptP]
    exact nz

end Blanc.V4.Proof

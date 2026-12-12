import Blanc.Uniswap.V4.Proof.SwapGhost
import Blanc.Uniswap.V4.Proof.PoolSlotsApart
import Blanc.Lift.UniswapV4.PoolManager.SwapProtocolCredit

/-!
# What a swap's update leaves alone, and its book

A swap's update writes record words of three kinds of preimage: the pool's base, the pool's ticks,
and the accrued-fee word of the currency paid in (`SwapWrites`). This module reads the walk's three
world frames (the internal swap's `SwapCoreFrame`, the protocol credit's `SwapProtocolCredit`, and
the storage-quiet tail to the segment's end) as one statement about the manager's words
(`swapUpdate_kept`), derives from it the words `swap_relOn` asks to be unchanged, and closes the
update's accounting. `swapUpdate_book_unwrapped` covers the whole protocol share and the
swap's unposted delta. `swapUpdate_book` derives the inequality for the stored counter.

The book inequality needs the pool's two currencies to differ: with `currency0 = currency1` the
book counts only side 0 of the pool's potential while the protocol share of a one-for-zero swap is
credited in that same currency. An initialized pool has `currency0 < currency1` (only `initialize`
writes a first price, and it checks the order); the hypothesis is explicit here.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift.UniswapV4.PoolManager

/-- **The records a swap's update may write**, among the listed preimages: the pool's base, its
ticks, and the accrued-fee word of the currency `cur` paid in. -/
def SwapWrites (T : List Bytes) (key : PoolKey) (cur : Address) (x : Bytes) : Prop :=
  x ∈ T ∧ (x = poolPre key ∨ (∃ t, x = tickPre key t) ∨ x = feesPre cur)

/-- A preimage whose mapping is none of the pools mapping, the pool's tick lane and the fee
mapping is not written. -/
private theorem unwritten_of_base {T : List Bytes} {key : PoolKey} {cur : Address} {y : Bytes} {b : Nat}
    (base : wordAt y 1 = b) (pools : b ≠ 6) (ticks : b ≠ hashSlot (poolPre key) 4) (fees : b ≠ 1) :
    ¬ SwapWrites T key cur y := by
  rintro ⟨-, rfl | ⟨t, rfl⟩ | rfl⟩
  · exact pools (base.symm.trans (preBase_poolPre key))
  · exact ticks (base.symm.trans (preBase_tickPre key t))
  · exact fees (base.symm.trans (preBase_feesPre cur))

private theorem lane_unwritten {T : List Bytes} (apart : PreApart (T ++ constantPres)) {key k : PoolKey}
    {cur : Address} (pool : poolPre key ∈ T) (other : poolPre k ∈ T) {y : Bytes} {lane : Nat}
    (base : wordAt y 1 = hashSlot (poolPre k) lane) (width : lane < 8) (ne : poolPre k ≠ poolPre key ∨ lane ≠ 4) :
    ¬ SwapWrites T key cur y :=
  unwritten_of_base base
    (apart.2 _ (List.mem_append_left _ other) _ (mem_slotOffsets width) 6 (by decide))
    (hashSlot_ne_of_preApart apart (List.mem_append_left _ other) (List.mem_append_left _ pool)
      (mem_slotOffsets width) (mem_slotOffsets (by decide)) ne)
    (apart.2 _ (List.mem_append_left _ other) _ (mem_slotOffsets width) 1 (by decide))

private theorem otherPool_unwritten {T : List Bytes} (apart : PreApart (T ++ constantPres)) {key k : PoolKey}
    {cur : Address} (pool : poolPre key ∈ T) (ne : poolPre k ≠ poolPre key) : ¬ SwapWrites T key cur (poolPre k) := by
  rintro ⟨-, eq | ⟨t, eq⟩ | eq⟩
  · exact ne eq
  · have base := (preBase_poolPre k).symm.trans ((congrArg (wordAt · 1) eq).trans (preBase_tickPre key t))
    exact apart.2 _ (List.mem_append_left _ pool) 4 (mem_slotOffsets (by decide)) 6 (by decide) base.symm
  · have base := (preBase_poolPre k).symm.trans ((congrArg (wordAt · 1) eq).trans (preBase_feesPre cur))
    cases base

private theorem otherFee_unwritten {T : List Bytes} (apart : PreApart (T ++ constantPres)) {key : PoolKey}
    {cur c : Address} (pool : poolPre key ∈ T) (ne : c ≠ cur) : ¬ SwapWrites T key cur (feesPre c) := by
  rintro ⟨-, eq | ⟨t, eq⟩ | eq⟩
  · have base := (preBase_feesPre c).symm.trans ((congrArg (wordAt · 1) eq).trans (preBase_poolPre key))
    cases base
  · have base := (preBase_feesPre c).symm.trans ((congrArg (wordAt · 1) eq).trans (preBase_tickPre key t))
    exact apart.2 _ (List.mem_append_left _ pool) 4 (mem_slotOffsets (by decide)) 1 (by decide) base.symm
  · exact ne (feesPre_inj eq)

/-- The manager's words outside the swap's records are kept from `W` to `W'`. -/
def SwapKept (T : List Bytes) (key : PoolKey) (cur : Address) (W W' : World) : Prop :=
  ∀ k < 2 ^ 256, (∀ x, SwapWrites T key cur x → ∀ j ∈ slotOffsets, k ≠ hashSlot x j) →
    sload manager W' k = sload manager W k

/-- `SwapKept` over a list holds over any list that contains it. -/
theorem SwapKept.mono {T T' : List Bytes} {key : PoolKey} {cur : Address} {W W' : World}
    (kept : SwapKept T key cur W W') (sub : ∀ x ∈ T, x ∈ T') : SwapKept T' key cur W W' :=
  fun k lt un => kept k lt fun x written => un x ⟨sub x written.1, written.2⟩

/-- The swap's listed reads over a list are listed over any list that contains it. -/
theorem swapCoreListed_mono {T T' : List Bytes} {key : PoolKey} {v : Blanc.CL.PoolView} {q : Blanc.CL.SwapParams}
    (reads : SwapCoreListed T key v q) (sub : ∀ x ∈ T, x ∈ T') : SwapCoreListed T' key v q :=
  fun pf lp sf fees x reach =>
    ⟨fun go => sub _ ((reads pf lp sf fees x reach).1 go), fun cross => sub _ ((reads pf lp sf fees x reach).2 cross)⟩

/-- Agreement of two views over a list restricts to any list it contains. -/
theorem viewAgreesOn_anti {T T' : List Bytes} {key : PoolKey} {v v' : Blanc.CL.PoolView}
    (agrees : ViewAgreesOn T key v v') (sub : ∀ x ∈ T', x ∈ T) : ViewAgreesOn T' key v v' :=
  ⟨agrees.1, agrees.2.1, agrees.2.2.1, agrees.2.2.2.1, agrees.2.2.2.2.1,
    fun t width member => agrees.2.2.2.2.2 t width (sub _ member)⟩

section Kept

variable {T : List Bytes} {key : PoolKey} {cur : Address} {W W' : World}

private theorem SwapKept.word (kept : SwapKept T key cur W W') (apart : PreApart (T ++ constantPres))
    {y : Bytes} (listed : y ∈ T) (un : ¬ SwapWrites T key cur y) {j : Nat} (width : j < 8) :
    sload manager W' (hashSlot y j) = sload manager W (hashSlot y j) :=
  sload_kept_of_unwritten apart (fun _ h => h.1) kept listed un (mem_slotOffsets width)

/-- The pool's hashed bitmap words are kept. -/
theorem SwapKept.bitmap (kept : SwapKept T key cur W W') (apart : PreApart (T ++ constantPres))
    (pool : poolPre key ∈ T) (pos : Int) (listed : bitmapPre key pos ∈ T) :
    bitmapWord W' key pos = bitmapWord W key pos :=
  kept.word apart listed (lane_unwritten apart pool pool (preBase_bitmapPre key pos) (by decide)
    (Or.inr (by decide))) (by decide)

/-- The pool's hashed position records are kept. -/
theorem SwapKept.positions (kept : SwapKept T key cur W W') (apart : PreApart (T ++ constantPres))
    (pool : poolPre key ∈ T) (k : Blanc.CL.Model.V4KeyW) (listed : positionPre (posOf key k) ∈ T) :
    positionLiquidity W' (posOf key k) = positionLiquidity W (posOf key k) ∧
      positionLast W' (posOf key k) 0 = positionLast W (posOf key k) 0 ∧
      positionLast W' (posOf key k) 1 = positionLast W (posOf key k) 1 := by
  have word (j : Nat) (width : j < 8) := kept.word apart listed
    (lane_unwritten apart pool pool (preBase_positionPre (posOf key k)) (by decide) (Or.inr (by decide))) width
  unfold positionLiquidity positionLast
  rw [word 0 (by decide), show (1 : Nat) + (0 : Fin 2).val = 1 from rfl,
    show (1 : Nat) + (1 : Fin 2).val = 2 from rfl, word 1 (by decide), word 2 (by decide)]
  exact ⟨rfl, rfl, rfl⟩

/-- Every other touched pool keeps its masked store. -/
theorem SwapKept.others (kept : SwapKept T key cur W W') (apart : PreApart (T ++ constantPres))
    (listed : key ∈ poolKeysOf T) (k : PoolKey) (hk : k ∈ poolKeysOf T) (ne : k ≠ key) :
    poolStoreOn T W' k = poolStoreOn T W k := by
  obtain ⟨id, pool⟩ := mem_poolKeysOf_iff.mp listed
  obtain ⟨idK, poolK⟩ := mem_poolKeysOf_iff.mp hk
  have apartPools : poolPre k ≠ poolPre key := poolPre_ne_of_ne apart id idK ne
  refine poolStoreOn_eq_of_kept (fun m j width => ?_) (fun t m j width => ?_) (fun pos m => ?_)
    (fun p m j width => ?_)
  · exact kept.word apart m (otherPool_unwritten apart pool apartPools) width
  · exact kept.word apart m (lane_unwritten apart pool poolK (preBase_tickPre k t) (by decide) (Or.inl apartPools)) width
  · exact kept.word apart m (lane_unwritten apart pool poolK (preBase_bitmapPre k pos) (by decide)
      (Or.inr (by decide))) (by decide)
  · exact kept.word apart m (lane_unwritten apart pool poolK (preBase_positionPre (posOf k p)) (by decide)
      (Or.inr (by decide))) width

/-- Every other hashed pool keeps its stored price. -/
theorem SwapKept.sqrtPrice_other (kept : SwapKept T key cur W W') (apart : PreApart (T ++ constantPres))
    (pool : poolPre key ∈ T) {k : PoolKey} (listed : poolPre k ∈ T) (ne : poolPre k ≠ poolPre key) :
    sqrtPrice W' k = sqrtPrice W k := by
  unfold sqrtPrice slot0 poolBase
  rw [kept.word apart listed (otherPool_unwritten apart pool ne) (by decide)]

/-- Every touched holder's hashed claim is kept. -/
theorem SwapKept.claim (kept : SwapKept T key cur W W') (apart : PreApart (T ++ constantPres))
    (pool : poolPre key ∈ T) (c h : Address) (holder : h ∈ claimHoldersOf T) (listed : claimOuterPre h c ∈ T) :
    claimBalance W' c h = claimBalance W c h := by
  have inner : claimInnerPre h ∈ T := mem_claimHoldersOf_iff.mp holder
  refine kept.word apart listed (unwritten_of_base (preBase_claimOuterPre h c) ?_ ?_ ?_) (by decide)
  · exact apart.2 _ (List.mem_append_left _ inner) _ (mem_slotOffsets (by decide)) 6 (by decide)
  · exact hashSlot_ne_of_preApart apart (List.mem_append_left _ inner) (List.mem_append_left _ pool)
      (mem_slotOffsets (by decide)) (mem_slotOffsets (by decide)) (Or.inr (by decide))
  · exact apart.2 _ (List.mem_append_left _ inner) _ (mem_slotOffsets (by decide)) 1 (by decide)

/-- The accrued fees of every other hashed currency are kept. -/
theorem SwapKept.fees (kept : SwapKept T key cur W W') (apart : PreApart (T ++ constantPres))
    (pool : poolPre key ∈ T) (c : Address) (ne : c ≠ cur) (listed : feesPre c ∈ T) :
    protocolFeesAccrued W' c = protocolFeesAccrued W c :=
  kept.word apart listed (otherFee_unwritten apart pool ne) (by decide)

end Kept

/-! ## The walk's frames as `SwapKept` -/

private theorem liftBase_word (key : PoolKey) (j : Nat) (hj : j < 2 ^ 256) :
    (liftBase key + Nat.toU256 j).toNat = hashSlot (poolPre key) j := by
  rw [← Blanc.Lift.UniswapV4.PoolManager.poolBase_add key hj, poolBase_add]

/-- Every word the internal swap may write is a record word of the pool's base or of one of its
hashed ticks. -/
theorem swapStoreKey_written {T : List Bytes} {key : PoolKey} {q : Blanc.CL.SwapParams} {j : U256}
    (store : SwapStoreKey T key q j) (pool : poolPre key ∈ T) :
    ∃ x, x ∈ T ∧ (x = poolPre key ∨ ∃ t, x = tickPre key t) ∧ ∃ i < 8, j.toNat = hashSlot x i := by
  rcases store with base | ⟨t, width, listed, word⟩
  · refine ⟨poolPre key, pool, Or.inl rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at base
    rcases base with rfl | rfl | rfl
    · exact ⟨0, by decide, by rw [← liftBase_word key 0 (by decide)]; exact congrArg U256.toNat (U256.add_zero _).symm⟩
    · exact ⟨3, by decide, liftBase_word key 3 (by decide)⟩
    · cases q.zeroForOne
      · exact ⟨2, by decide, liftBase_word key 2 (by decide)⟩
      · exact ⟨1, by decide, liftBase_word key 1 (by decide)⟩
  · have tick : tickOf (wordOfInt t) = ⟨t, width⟩ := by
      rw [wordOfInt_eq_intW]
      exact tickOf_intW ⟨t, width⟩
    refine ⟨tickPre key t, listed, Or.inr ⟨t, rfl⟩, ?_⟩
    rcases word with rfl | rfl
    · exact ⟨1, by decide, by rw [tickWord_eq, tick]; rfl⟩
    · exact ⟨2, by decide, by rw [tickWord_eq, tick]; rfl⟩

/-- **The update's three frames, composed.** The internal swap (`W` to `W1`), the protocol credit
in the currency paid in (`W1` to `W2`, its preimage hashed when the share is nonzero) and a tail
that keeps the manager's storage (`W2` to `W3`) keep every word outside the swap's records. -/
theorem swapUpdate_kept {T : List Bytes} {key : PoolKey} {q : Blanc.CL.SwapParams} {W W1 W2 W3 : World}
    {ctx : CallContext} {currency amount : U256} (pool : poolPre key ∈ T)
    (frame : SwapCoreFrame T key q W W1) (credit : SwapProtocolCredit ctx currency amount W1 W2)
    (recipient : ctx.recipient = manager) (hashed : amount ≠ 0 → feesPre currency.toAddress ∈ T)
    (tail : ∀ k, sload manager W3 k = sload manager W2 k) :
    SwapKept T key currency.toAddress W W3 := by
  intro k lt un
  have second : sload manager W2 k = sload manager W1 k := by
    by_cases zero : amount = 0
    · rw [credit.unchanged zero]
    · have keptWord := credit.frame.storage k.toU256 (by
        intro hit
        have eq := congrArg U256.toNat (List.mem_singleton.mp hit)
        rw [U256.toNat_toU256_of_lt lt, feesSlot_eq] at eq
        exact un _ ⟨hashed zero, Or.inr (Or.inr rfl)⟩ 0 (mem_slotOffsets (by decide)) eq)
      rw [recipient] at keptWord
      exact congrArg U256.toNat keptWord
  have first : sload manager W1 k = sload manager W k := by
    refine congrArg U256.toNat (frame.storage k.toU256 fun store => ?_)
    obtain ⟨x, listed, kind, i, width, eq⟩ := swapStoreKey_written store pool
    rw [U256.toNat_toU256_of_lt lt] at eq
    exact un x ⟨listed, kind.elim Or.inl (fun t => Or.inr (Or.inl t))⟩ i (mem_slotOffsets width) eq
  exact (tail k).trans (second.trans first)

/-- The pool's two fee fields survive the update: the internal swap writes them back, and neither
the credit nor the tail writes the pool's first word. -/
theorem swapUpdate_fees {T : List Bytes} (apart : PreApart (T ++ constantPres)) {key : PoolKey}
    {q : Blanc.CL.SwapParams} {W W1 W2 W3 : World} {ctx : CallContext} {currency amount : U256}
    (pool : poolPre key ∈ T) (frame : SwapCoreFrame T key q W W1)
    (credit : SwapProtocolCredit ctx currency amount W1 W2) (recipient : ctx.recipient = manager)
    (hashed : amount ≠ 0 → feesPre currency.toAddress ∈ T)
    (tail : ∀ k, sload manager W3 k = sload manager W2 k) :
    protocolFee W3 key = protocolFee W key ∧ lpFee W3 key = lpFee W key := by
  have first : slot0 W2 key = slot0 W1 key := by
    by_cases zero : amount = 0
    · rw [credit.unchanged zero]
    · have keptWord := credit.frame.storage (Nat.toU256 (poolBase key)) (by
        intro hit
        have eq := congrArg U256.toNat (List.mem_singleton.mp hit)
        rw [U256.toNat_toU256_of_lt (show poolBase key < 2 ^ 256 from hashSlot_lt _ _), feesSlot_eq] at eq
        exact hashSlot_ne_of_preApart apart (List.mem_append_left _ pool) (List.mem_append_left _ (hashed zero))
          (mem_slotOffsets (by decide)) (mem_slotOffsets (by decide))
          (Or.inl fun same => by
            have base := (preBase_poolPre key).symm.trans ((congrArg (wordAt · 1) same).trans (preBase_feesPre _))
            cases base) eq)
      rw [recipient] at keptWord
      exact congrArg U256.toNat keptWord
  have whole : slot0 W3 key = slot0 W1 key := (tail _).trans first
  exact ⟨(show protocolFee W3 key = protocolFee W1 key by unfold protocolFee; rw [whole]).trans frame.protocolFee,
    (show lpFee W3 key = lpFee W1 key by unfold lpFee; rw [whole]).trans frame.lpFee⟩

/-- The manager stores the sum reduced to a single 256-bit word. -/
theorem swapUpdate_accrued_word {T : List Bytes} (apart : PreApart (T ++ constantPres)) {key : PoolKey}
    {q : Blanc.CL.SwapParams} {W W1 W2 W3 : World} {ctx : CallContext} {currency amount : U256}
    (pool : poolPre key ∈ T) (frame : SwapCoreFrame T key q W W1)
    (credit : SwapProtocolCredit ctx currency amount W1 W2) (recipient : ctx.recipient = manager)
    (listed : feesPre currency.toAddress ∈ T) (tail : ∀ k, sload manager W3 k = sload manager W2 k) :
    protocolFeesAccrued W3 currency.toAddress =
      (protocolFeesAccrued W currency.toAddress + amount.toNat) % 2 ^ 256 := by
  have slot : sload manager W1 (hashSlot (feesPre currency.toAddress) 0) =
      sload manager W (hashSlot (feesPre currency.toAddress) 0) := by
    refine congrArg U256.toNat (frame.storage _ fun store => ?_)
    obtain ⟨x, member, kind, i, width, eq⟩ := swapStoreKey_written store pool
    rw [U256.toNat_toU256_of_lt (hashSlot_lt _ _)] at eq
    have same := (apart.1 _ (List.mem_append_left _ listed) _ (List.mem_append_left _ member) 0
      (mem_slotOffsets (by decide)) i (mem_slotOffsets width) eq).1
    rcases kind with rfl | ⟨t, rfl⟩
    · have base := (preBase_feesPre _).symm.trans ((congrArg (wordAt · 1) same).trans (preBase_poolPre key))
      cases base
    · have base := (preBase_feesPre _).symm.trans ((congrArg (wordAt · 1) same).trans (preBase_tickPre key t))
      exact apart.2 _ (List.mem_append_left _ pool) 4 (mem_slotOffsets (by decide)) 1 (by decide) base.symm
  have added := congrArg U256.toNat credit.accrued
  rw [recipient, U256.toNat_add, Nat.lowBits_eq] at added
  have word (w : World) : (sget w manager (Blanc.Lift.keccakTwoWords currency.toAddress.toU256 1)).toNat =
      sload manager w (hashSlot (feesPre currency.toAddress) 0) := by
    unfold Blanc.Chain.sload sget
    rw [← feesSlot_eq, toU256_toNat]
  rw [word, word] at added
  unfold protocolFeesAccrued
  rw [tail, added, slot]

/-- The accrued fees of the currency paid in rise by at most the protocol's share: the internal
swap keeps the word, the credit adds the share modulo `2^256`, and the tail keeps it. -/
theorem swapUpdate_accrued {T : List Bytes} (apart : PreApart (T ++ constantPres)) {key : PoolKey}
    {q : Blanc.CL.SwapParams} {W W1 W2 W3 : World} {ctx : CallContext} {currency amount : U256}
    (pool : poolPre key ∈ T) (frame : SwapCoreFrame T key q W W1)
    (credit : SwapProtocolCredit ctx currency amount W1 W2) (recipient : ctx.recipient = manager)
    (listed : feesPre currency.toAddress ∈ T) (tail : ∀ k, sload manager W3 k = sload manager W2 k) :
    protocolFeesAccrued W3 currency.toAddress ≤ protocolFeesAccrued W currency.toAddress + amount.toNat := by
  rw [swapUpdate_accrued_word apart pool frame credit recipient listed tail]
  exact Nat.mod_le _ _

/-! ## The update's book -/

/-- **The swap's unposted amount** in currency `c`: the side of the swap's delta that `c` is. -/
def swapPending (key : PoolKey) (res : Blanc.CL.SwapResult) (c : Address) : Int :=
  match key.side c with
  | some i => if i = 0 then res.delta.1 else res.delta.2
  | none => 0

/-- Replacing one pool's model pool moves the potential sum by that pool's term. -/
theorem potentialSum_replace {T : List Bytes} {G G' : Ghost} {key : PoolKey} (listed : key ∈ poolKeysOf T)
    (others : ∀ k, k ≠ key → G' k = G k) (f : PoolKey → Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW → ℚ) :
    ((poolKeysOf T).map fun k => f k (G' k)).sum =
      ((poolKeysOf T).map fun k => f k (G k)).sum + (f key (G' key) - f key (G key)) := by
  have perm : (poolKeysOf T).Perm (key :: (poolKeysOf T).erase key) := List.perm_cons_erase listed
  have rest : ((poolKeysOf T).erase key).map (fun k => f k (G' k)) =
      ((poolKeysOf T).erase key).map (fun k => f k (G k)) :=
    List.map_congr_left fun k hk => by
      have ne : k ≠ key := fun same => by
        subst same
        exact (List.nodup_cons.mp (perm.nodup_iff.mp (List.nodup_dedup _))).1 hk
      rw [others k ne]
  rw [(perm.map _).sum_eq, (perm.map _).sum_eq, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, rest]
  ring

/-- Substitute a mathematical protocol balance for the stored word in
the manager's book. This balance can include fees carried across earlier wraps. -/
def bookWithProtocol (T : List Bytes) (w : World) (G : Ghost) (c : Address) (balance : ℚ) : ℚ :=
  book T w G c - (if feesPre c ∈ T then (protocolFeesAccrued w c : ℚ) else 0) + balance

/-- The entire protocol share fits the swap's inequality before reducing
the counter to a word. No premise about the updated fee word is needed. -/
theorem swapUpdate_book_unwrapped {T : List Bytes} {W W' : World} {G : Ghost} {key : PoolKey}
    {q : Blanc.CL.SwapParams} {res : Blanc.CL.SwapResult} {cur : Address}
    (apart : PreApart (T ++ constantPres)) (listed : key ∈ poolKeysOf T)
    (distinct : key.currency0 ≠ key.currency1) (rel : RelOn T W G)
    (initialized : (poolView W key).sqrtPrice ≠ 0)
    (lo : -2 ^ 255 ≤ q.amountSpecified) (hi : q.amountSpecified < 2 ^ 255)
    (reads : SwapCoreListed T key (poolView W key) q)
    (swapped : Blanc.CL.swap (poolView W key) q = .ok res)
    (agrees : ViewAgreesOn T key (poolView W' key) res.view)
    (protocol : Blanc.V4.protocolFee W' key = Blanc.V4.protocolFee W key)
    (lp : Blanc.V4.lpFee W' key = Blanc.V4.lpFee W key)
    (kept : SwapKept T key cur W W')
    (input : cur = if q.zeroForOne then key.currency0 else key.currency1)
    (transient : ∀ k, tload manager W' k = tload manager W k) :
    ∃ G' : Ghost, RelOn T W' G' ∧ (∀ k, k ≠ key → G' k = G k) ∧
      (Blanc.CL.TickMath.minSqrtPrice ≤ sqrtPrice W' key ∧ sqrtPrice W' key < Blanc.CL.TickMath.maxSqrtPrice) ∧
      ∀ c prior, bookWithProtocol T W' G' c (prior + if c = cur then (res.amountToProtocol : ℚ) else 0)
        + (swapPending key res c : ℚ) ≤ bookWithProtocol T W G c prior := by
  have pool : poolPre key ∈ T := (mem_poolKeysOf_iff.mp listed).2
  obtain ⟨G', rel', others, law, inv, refines⟩ := swap_relOn rel listed initialized lo hi reads swapped agrees
    protocol lp (kept.bitmap apart pool) (kept.positions apart pool) (kept.others apart listed)
  refine ⟨G', rel', others, refinesOn_price_range pool inv refines, fun c prior => ?_⟩
  have claims : ((claimHoldersOf T).map fun h => if claimOuterPre h c ∈ T then (claimBalance W' c h : ℚ) else 0) =
      (claimHoldersOf T).map fun h => if claimOuterPre h c ∈ T then (claimBalance W c h : ℚ) else 0 :=
    List.map_congr_left fun h holder => by
      by_cases outer : claimOuterPre h c ∈ T
      · rw [ite_eq_left outer, ite_eq_left outer, kept.claim apart pool c h holder outer]
      · rw [ite_eq_right outer, ite_eq_right outer]
  have deltas : ((deltaAccountsOf T c).map fun a => (delta W' a c : ℚ)) =
      (deltaAccountsOf T c).map fun a => (delta W a c : ℚ) :=
    List.map_congr_left fun a _ => by unfold delta; rw [transient]
  have pots := potentialSum_replace (T := T) listed others
    (fun k s => match k.side c with | some i => s.potential i | none => 0)
  unfold bookWithProtocol book
  rw [claims, deltas]
  have term : (match key.side c with | some i => (G' key).potential i | none => (0 : ℚ)) -
      (match key.side c with | some i => (G key).potential i | none => 0) +
        (if c = cur then (res.amountToProtocol : ℚ) else 0) + (swapPending key res c : ℚ) ≤ 0 := by
    unfold swapPending PoolKey.side
    by_cases zero : c = key.currency0
    · rw [ite_eq_left zero]
      dsimp only
      have side := law 0
      simp only [swapCharge, Blanc.CL.Model.Charge.protocol, Blanc.CL.Model.Charge.amount, ↓reduceIte,
        Int.cast_neg] at side
      rw [ite_eq_left rfl]
      by_cases dir : q.zeroForOne = true
      · rw [ite_eq_left dir] at side
        split
        · linarith
        · linarith
      · rw [ite_eq_right dir] at input
        have other : c ≠ cur := fun same => distinct (zero.symm.trans (same.trans input))
        rw [ite_eq_right other]
        have nonneg : (0 : ℚ) ≤ ((if q.zeroForOne = true then res.amountToProtocol else 0 : Nat) : ℚ) :=
          Nat.cast_nonneg _
        linarith
    · by_cases one : c = key.currency1
      · rw [ite_eq_right zero, ite_eq_left one]
        dsimp only
        have side := law 1
        simp only [swapCharge, Blanc.CL.Model.Charge.protocol, Blanc.CL.Model.Charge.amount,
          show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Int.cast_neg] at side
        rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
        by_cases dir : q.zeroForOne = true
        · rw [ite_eq_left dir] at input
          have other : c ≠ cur := fun same => zero (same.trans input)
          rw [ite_eq_right other]
          have nonneg : (0 : ℚ) ≤ ((if q.zeroForOne = true then 0 else res.amountToProtocol : Nat) : ℚ) :=
            Nat.cast_nonneg _
          linarith
        · rw [ite_eq_right dir] at side
          split
          · linarith
          · linarith
      · rw [ite_eq_right zero, ite_eq_right one]
        dsimp only
        have other : c ≠ cur := fun same => by
          rw [input] at same
          split at same
          · exact zero same
          · exact one same
        rw [ite_eq_right other]
        norm_num only [Int.cast_zero, add_zero, sub_self, le_refl]
  have arith (A F' F P' P D pend X Y x : ℚ) (moved : P' = P + (X - Y))
      (side : X - Y + x + pend ≤ 0) :
      A + F' + P' + D - F' + (prior + x) + pend ≤ A + F + P + D - F + prior := by linarith
  exact arith _ _ _ _ _ _ _ _ _ _ pots term

/-- **The update's book.** From a ghost related to the world `W` at the pool's swap, an initialized
pool with two different currencies, the walk's result (`swapped`, its listed reads, the stored words
at the end agreeing with the result's view, the fee fields kept), the words outside the swap's
records kept (`SwapKept`), the accrued fees of the currency paid in raised by at most the protocol's
share, and the manager's transient words kept: some ghost is related to the world `W'` at the end,
the pool's price there lies in `[MIN_SQRT_PRICE, MAX_SQRT_PRICE)`, and for every currency the book
there plus the swap's unposted amount is at most the book at the start. -/
theorem swapUpdate_book {T : List Bytes} {W W' : World} {G : Ghost} {key : PoolKey}
    {q : Blanc.CL.SwapParams} {res : Blanc.CL.SwapResult} {cur : Address}
    (apart : PreApart (T ++ constantPres)) (listed : key ∈ poolKeysOf T)
    (distinct : key.currency0 ≠ key.currency1) (rel : RelOn T W G)
    (initialized : (poolView W key).sqrtPrice ≠ 0)
    (lo : -2 ^ 255 ≤ q.amountSpecified) (hi : q.amountSpecified < 2 ^ 255)
    (reads : SwapCoreListed T key (poolView W key) q)
    (swapped : Blanc.CL.swap (poolView W key) q = .ok res)
    (agrees : ViewAgreesOn T key (poolView W' key) res.view)
    (protocol : Blanc.V4.protocolFee W' key = Blanc.V4.protocolFee W key)
    (lp : Blanc.V4.lpFee W' key = Blanc.V4.lpFee W key)
    (kept : SwapKept T key cur W W')
    (input : cur = if q.zeroForOne then key.currency0 else key.currency1)
    (accrued : feesPre cur ∈ T → protocolFeesAccrued W' cur ≤ protocolFeesAccrued W cur + res.amountToProtocol)
    (transient : ∀ k, tload manager W' k = tload manager W k) :
    ∃ G' : Ghost, RelOn T W' G' ∧ (∀ k, k ≠ key → G' k = G k) ∧
      (Blanc.CL.TickMath.minSqrtPrice ≤ sqrtPrice W' key ∧ sqrtPrice W' key < Blanc.CL.TickMath.maxSqrtPrice) ∧
      ∀ c, book T W' G' c + (swapPending key res c : ℚ) ≤ book T W G c := by
  obtain ⟨G', rel', others, price, full⟩ := swapUpdate_book_unwrapped apart listed distinct rel
    initialized lo hi reads swapped agrees protocol lp kept input transient
  refine ⟨G', rel', others, price, fun c => ?_⟩
  have pool : poolPre key ∈ T := (mem_poolKeysOf_iff.mp listed).2
  have fees : (if feesPre c ∈ T then (protocolFeesAccrued W' c : ℚ) else 0) ≤
      (if feesPre c ∈ T then (protocolFeesAccrued W c : ℚ) else 0) +
        (if c = cur then (res.amountToProtocol : ℚ) else 0) := by
    by_cases seen : feesPre c ∈ T
    · rw [ite_eq_left seen, ite_eq_left seen]
      by_cases same : c = cur
      · subst same
        rw [ite_eq_left rfl]
        exact_mod_cast accrued seen
      · rw [ite_eq_right same, kept.fees apart pool c same seen, add_zero]
    · rw [ite_eq_right seen, ite_eq_right seen, zero_add]
      split
      · exact Nat.cast_nonneg _
      · exact le_refl 0
  have gross := full c (if feesPre c ∈ T then (protocolFeesAccrued W c : ℚ) else 0)
  unfold bookWithProtocol at gross
  linarith only [gross, fees]

end Blanc.V4.Proof

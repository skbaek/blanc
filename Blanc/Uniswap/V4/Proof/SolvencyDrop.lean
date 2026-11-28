import Blanc.Uniswap.V4.Proof.SolvencyTransport

/-!
# The transient drop at a transaction's end (history part D5, row 9's first sub-step)

Goal `blanc-uniswap-line-v1`, unit hist-d5 (the master's ruling 3 on part D4's finding 3). At the
first settlement sub-step of a transaction the world loses its transient storage. This is not a
word-equality step (`WordsEq` fails: a synced currency can survive to the transaction's end), so it
has its own transport: the book, the ghost relation and the lock facts read no transient word but
the touched deltas, the count and the lock, and at a place outside every frame the manager is
locked (`StackLocks`' clause (iii)), so every touched delta is zero (`LockFacts.lockedZero`) and
the count is zero. Dropping transient storage then moves the book by nothing, keeps the count's
fact (both sides zero), keeps the lock, and removes the synced pair, so I2 holds vacuously.

* `book_drop`, `relOn_sload`: the book and the relation across a world with the same persistent
  words, empty transient words and touched deltas zero before;
* `solvInvToken_drop`, `solvInvEther_drop`, `ghostInv_drop`: the invariants carried between two
  places outside every frame across such a world change.

The address-word round trip `wordAddr (wordAt (addrWord a ++ addrWord c) 1) = c` is proved here as
a private copy (`deltaPre_currency`); unit G1's `Blanc/Chain/AddrWords.lean` had not landed on the
goal branch when this was written, and `OwedEncoding.lean`'s copy sits above fee accrual.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

open Classical

/-! ## The address words of a delta preimage (private copy, to swap for G1's) -/

private theorem dropWordAt_toBytes_append (y : U256) (rest : Bytes) : wordAt (y.toBytes ++ rest) 0 = y.toNat := by
  unfold wordAt
  rw [Nat.mul_zero, List.drop_zero, List.take_left' (U256.length_toBytes y), U256.toU256_toBytes]

private theorem dropWordAt_append_succ {z : Bytes} (hz : z.length = 32) (rest : Bytes) (i : Nat) :
    wordAt (z ++ rest) (i + 1) = wordAt rest i := by
  unfold wordAt
  rw [show 32 * (i + 1) = 32 + 32 * i by omega, ← List.drop_drop, List.drop_left' hz]

private theorem dropWordAddr_toNat (a : Address) : wordAddr a.toU256.toNat = a := by
  have hlt : a.toU256.toNat < 2 ^ 160 := by
    rcases a with ⟨hi, lo⟩
    have hhi : hi.toNat < 2 ^ 32 := hi.toBitVec.isLt
    have hlo : lo.toNat < 2 ^ 128 := U128.toNat_lt
    have h : (Address.toU256 (hi, lo)).toNat = hi.toUInt64.toNat * 2 ^ 128 + lo.toNat := by
      change ((((0 : UInt64).toNat <<< 64 ||| hi.toUInt64.toNat) <<< 128) ||| lo.toNat) = _
      rw [UInt64.toNat_zero, Nat.zero_shiftLeft, Nat.zero_or,
        ← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.shiftLeft_eq]
    rw [h, UInt32.toNat_toUInt64]
    omega
  unfold wordAddr bits
  rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hlt, toU256_toNat, toAddress_toU256]

/-- A delta preimage's first word reads back as its target. -/
theorem deltaPre_target (a c : Address) : wordAddr (wordAt (deltaPre a c) 0) = a := by
  unfold deltaPre addrWord
  rw [dropWordAt_toBytes_append, dropWordAddr_toNat]

/-- **The address-word round trip**: a delta preimage's second word reads back as its currency. -/
theorem deltaPre_currency (a c : Address) : wordAddr (wordAt (deltaPre a c) 1) = c := by
  unfold deltaPre addrWord
  rw [dropWordAt_append_succ (U256.length_toBytes _),
    show c.toU256.toBytes = c.toU256.toBytes ++ [] from (List.append_nil _).symm,
    dropWordAt_toBytes_append, dropWordAddr_toNat]

theorem deltaPre_length (a c : Address) : (deltaPre a c).length = 64 := by
  simp only [deltaPre, List.length_append, addrWord, U256.length_toBytes]

/-- A delta preimage in `S` is a touched delta preimage. -/
theorem mem_deltaPresOf_of {S : List Bytes} {x : Bytes} {a c : Address} (hx : x ∈ S) (he : deltaPre a c = x) :
    x ∈ deltaPresOf S := by
  subst he
  refine mem_deltaPresOf_iff.mpr ⟨hx, deltaPre_length a c, ?_⟩
  rw [deltaPre_target, deltaPre_currency]

/-! ## The book and the relation across a transient drop -/

theorem viewOn_sload {w w' : World} (h : ∀ k, sload manager w' k = sload manager w k) (S : List Bytes)
    (key : PoolKey) : viewOn S w' key = viewOn S w key := by
  unfold viewOn sqrtPrice tick protocolFee lpFee liquidity feeGrowthGlobal slot0 bitmapWord tickInfo
  simp only [h]

theorem poolStoreOn_sload {w w' : World} (h : ∀ k, sload manager w' k = sload manager w k) (S : List Bytes)
    (key : PoolKey) : poolStoreOn S w' key = poolStoreOn S w key := by
  unfold poolStoreOn positionLiquidity positionLast
  simp only [h, viewOn_sload h]

/-- **The ghost relation reads persistent words only.** -/
theorem relOn_sload {w w' : World} (h : ∀ k, sload manager w' k = sload manager w k) {S : List Bytes}
    {G : Ghost} (hS : RelOn S w G) : RelOn S w' G := by
  intro key hk
  rw [viewOn_sload h, poolStoreOn_sload h]
  exact hS key hk

/-- The book reads only the manager's persistent words and the listed delta words. -/
theorem book_kept_deltas {w w' : World} (hs : ∀ k, sload manager w' k = sload manager w k)
    {S : List Bytes} (kept : ∀ x ∈ deltaPresOf S, tload manager w' (hashSlot x 0) = tload manager w (hashSlot x 0))
    (G : Ghost) (c : Address) : book S w' G c = book S w G c := by
  have hd : ∀ a ∈ deltaAccountsOf S c, (delta w' a c : ℚ) = (delta w a c : ℚ) := by
    intro a ha
    unfold deltaAccountsOf at ha
    obtain ⟨x, hx, hpre, rfl⟩ := mem_filterMap_ite (List.mem_dedup.mp ha)
    unfold delta
    rw [hpre, kept x (mem_deltaPresOf_of hx hpre)]
  have hsum : ((deltaAccountsOf S c).map fun a => (delta w' a c : ℚ)).sum =
      ((deltaAccountsOf S c).map fun a => (delta w a c : ℚ)).sum := by
    rw [List.map_congr_left hd]
  unfold book
  rw [hsum]
  unfold claimBalance protocolFeesAccrued
  simp only [hs]

/-- **The book across a transient drop**: with the persistent words kept, every transient word of
`w'` zero, and every touched delta of `w` zero, the book is the same. -/
theorem book_drop {w w' : World} (hs : ∀ k, sload manager w' k = sload manager w k)
    (ht : ∀ k, tload manager w' k = 0) {S : List Bytes}
    (hz : ∀ x ∈ deltaPresOf S, tload manager w (hashSlot x 0) = 0) (G : Ghost) (c : Address) :
    book S w' G c = book S w G c :=
  book_kept_deltas hs (fun x hx => (ht _).trans (hz x hx).symm) G c

/-- With every transient word zero, the count of nonzero touched deltas is zero. -/
theorem nonzeroDeltas_drop {w : World} (ht : ∀ k, tload manager w k = 0) (S : List Bytes) :
    nonzeroDeltas S w = 0 := by
  unfold nonzeroDeltas
  rw [List.filter_eq_nil_iff.mpr fun x _ => by rw [ht]; exact fun h => (of_decide_eq_true h) rfl]
  rfl

theorem wordAddr_zero : wordAddr 0 = 0 := rfl

/-- With every transient word zero, no currency is synced. -/
theorem syncedCurrency_drop {w : World} (ht : ∀ k, tload manager w k = 0) : syncedCurrency w = 0 := by
  unfold syncedCurrency
  rw [ht]
  exact wordAddr_zero

/-- The lock facts after a transient drop: the count and every touched delta are zero. -/
theorem lockFacts_drop {hist : History} {p b : hist.Place} {L : Finset Bytes}
    (ht : ∀ k, tload manager (hist.world b) k = 0) : LockFacts hist p L b where
  count := by rw [nonzeroDeltas_drop ht]; exact ht _
  lockedZero := fun _ x _ => ht _

/-- The unattributed words are kept across a transient drop from `a` (their transient words read
zero at the root and after the drop). -/
theorem unattributedKept_drop {hist : History} {p a b : hist.Place} (hr : ManagerRooted hist p) (hab : a ≤ b)
    (ha : UnattributedKept hist p a) (hs : ∀ k, sload manager (hist.world b) k = sload manager (hist.world a) k)
    (ht : ∀ k, tload manager (hist.world b) k = 0) : UnattributedKept hist p b := by
  intro n hn hna
  have hna' : ¬ Attributed (spanPre manager hist p a ++ constantPres) n := by
    rintro (h | ⟨x, hx, j, hj, he⟩)
    · exact hna (Or.inl h)
    · refine hna (Or.inr ⟨x, ?_, j, hj, he⟩)
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ (spanPre_mono manager hist hab x h)
      · exact List.mem_append_right _ h
  rw [hs, ht, tload_root hr hn]
  exact ⟨(ha n hn hna').1, rfl⟩

/-! ## The invariants across a transient drop -/

/-- **The token invariant across a transient drop** between two places outside every frame: the
persistent words kept, every transient word zero after, the balance not lowered. -/
theorem solvInvToken_drop {hist : History} {c : Token} {p q a b : hist.Place} {L : Finset Bytes}
    (hr : ManagerRooted hist p) (hpa : p ≤ a) (hab : a ≤ b) (hbq : b ≤ q) (hs : HashesApart hist p q L)
    (hc : ParseZero (seeded hist p L a) (seeded hist p L b) (hist.world a)) (ha : SolvInvToken hist c p L a)
    (hoa : Outside hist a) (hob : Outside hist b)
    (hsl : ∀ k, sload manager (hist.world b) k = sload manager (hist.world a) k)
    (ht : ∀ k, tload manager (hist.world b) k = 0)
    (hbal : c.balance (hist.world a) manager ≤ c.balance (hist.world b) manager)
    (hcode : ManagerCoded hist b) : SolvInvToken hist c p L b := by
  obtain ⟨G, hrel, hle, -⟩ := ha.backed
  have hsub := seeded_mono (p := p) L hab
  have hf := freshIn_seeded hr hpa hab hbq hs ha.kept
  have hz := deltasZero_extend hf (ha.lock.lockedZero (locked_outside hoa ha.locks))
  have hbook : book (seeded hist p L b) (hist.world b) (extendGhost (seeded hist p L a) G) c.addr =
      book (seeded hist p L a) (hist.world a) G c.addr := by
    rw [book_drop hsl ht hz, book_extend G hsub hf hc]
  have hlb : Locked (hist.world b) := ht _
  have hlhs : lhsToken hist c p L b (extendGhost (seeded hist p L a) G) = lhsToken hist c p L a G := by
    unfold lhsToken
    rw [hbook, effUnposted_outside hob, effUnposted_outside hoa, inProgress_outside hob, inProgress_outside hoa]
  have hbal' : (c.balance (hist.world a) manager : ℚ) ≤ (c.balance (hist.world b) manager : ℚ) := by
    exact_mod_cast hbal
  refine ⟨hcode, unattributedKept_drop hr hab ha.kept hsl ht, ha.origins.transport hab hsl, lockFacts_drop ht,
    stackLocks_outside hob _ _ p hlb, extendGhost (seeded hist p L a) G,
    relOn_sload hsl (relOn_extend hsub hf hc hrel), by rw [hlhs]; linarith, fun hsy => ?_⟩
  rw [syncedCurrency_drop ht] at hsy
  exact absurd hsy.symm c.addr_ne_zero

/-- **The ether invariant across a transient drop.** -/
theorem solvInvEther_drop {hist : History} {p q a b : hist.Place} {L : Finset Bytes}
    (hr : ManagerRooted hist p) (hpa : p ≤ a) (hab : a ≤ b) (hbq : b ≤ q) (hs : HashesApart hist p q L)
    (hc : ParseZero (seeded hist p L a) (seeded hist p L b) (hist.world a)) (ha : SolvInvEther hist p L a)
    (hoa : Outside hist a) (hob : Outside hist b)
    (hsl : ∀ k, sload manager (hist.world b) k = sload manager (hist.world a) k)
    (ht : ∀ k, tload manager (hist.world b) k = 0)
    (hbal : etherBalance (hist.world a) ≤ etherBalance (hist.world b))
    (hcode : ManagerCoded hist b) : SolvInvEther hist p L b := by
  obtain ⟨G, hrel, hle⟩ := ha.backed
  have hsub := seeded_mono (p := p) L hab
  have hf := freshIn_seeded hr hpa hab hbq hs ha.kept
  have hz := deltasZero_extend hf (ha.lock.lockedZero (locked_outside hoa ha.locks))
  have hfl : ∀ j, Outside hist j → etherInFlight hist j = 0 ∧ etherSlack hist j = 0 := fun j hj => by
    unfold etherInFlight etherSlack
    rw [hj.2.1]
    exact ⟨rfl, rfl⟩
  have hlhs : lhsEther hist p L b (extendGhost (seeded hist p L a) G) = lhsEther hist p L a G := by
    unfold lhsEther
    rw [book_drop hsl ht hz, book_extend G hsub hf hc, effUnposted_outside hob, effUnposted_outside hoa,
      (hfl b hob).1, (hfl b hob).2, (hfl a hoa).1, (hfl a hoa).2]
  have hbal' : (etherBalance (hist.world a) : ℚ) ≤ (etherBalance (hist.world b) : ℚ) := by
    exact_mod_cast hbal
  exact ⟨hcode, unattributedKept_drop hr hab ha.kept hsl ht, ha.origins.transport hab hsl, lockFacts_drop ht,
    stackLocks_outside hob _ _ p (ht _), extendGhost (seeded hist p L a) G,
    relOn_sload hsl (relOn_extend hsub hf hc hrel), by rw [hlhs]; linarith⟩

/-- **The ghost invariant across a transient drop** (no lock fact needed: the relation reads
persistent words only). -/
theorem ghostInv_drop {hist : History} {p q a b : hist.Place} {L : Finset Bytes}
    (hr : ManagerRooted hist p) (hpa : p ≤ a) (hab : a ≤ b) (hbq : b ≤ q) (hs : HashesApart hist p q L)
    (hc : ParseZero (seeded hist p L a) (seeded hist p L b) (hist.world a)) (ha : GhostInv hist p L a)
    (hsl : ∀ k, sload manager (hist.world b) k = sload manager (hist.world a) k)
    (ht : ∀ k, tload manager (hist.world b) k = 0) (hcode : ManagerCoded hist b) : GhostInv hist p L b := by
  obtain ⟨G, hrel⟩ := ha.ghost
  exact ⟨hcode, unattributedKept_drop hr hab ha.kept hsl ht, ha.origins.transport hab hsl, extendGhost (seeded hist p L a) G,
    relOn_sload hsl (relOn_extend (seeded_mono L hab) (freshIn_seeded hr hpa hab hbq hs ha.kept) hc hrel)⟩

end Blanc.V4.Proof

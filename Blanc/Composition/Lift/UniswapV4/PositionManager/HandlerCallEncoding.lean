import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerCallKit
import Blanc.Composition.Lift.UniswapV4.PositionManager.ModifyCallHead

/-! The shared encoder at 0x43f9 writes the five key words, the parameters and the hook bytes.
Its callers provide the four parameter words at P and the selector at the new free pointer. -/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn HandlerBurnCall

/-- **The liquidity change in the parameter words**: the word at `p + 0x40`. -/
structure LiqP (M : Memory) (p l : U256) : Prop where
  eq : M.wordAt (p.toNat + 64) = l

/-- A write at or above `p + 0x60` keeps `LiqP`. -/
theorem LiqP.write {M : Memory} {p l : U256} {j : Nat} {bs : Bytes} (h : LiqP M p l)
    (hj : p.toNat + 96 ≤ j) : LiqP (M.write j bs) p l :=
  ⟨by rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h.eq]⟩

/-- **The liquidity change in the call's data**: the call's eighth word (word `7`, at `q + 0xe4`). -/
structure LiqQ (M : Memory) (q l : U256) : Prop where
  eq : M.wordAt (q.toNat + 0xe4) = l

/-- The liquidity change's copy to `q + 0xe4` gives `LiqQ`. -/
theorem LiqQ.copy {M : Memory} {q l : U256} {j : Nat} (hj : j = q.toNat + 0xe4) :
    LiqQ (M.write j l.toBytes) q l := by
  subst hj
  exact ⟨Memory.wordAt_write_self _ _ _⟩

/-- A write at or above `q + 0x104` keeps `LiqQ`. -/
theorem LiqQ.write {M : Memory} {q l : U256} {j : Nat} {bs : Bytes} (h : LiqQ M q l)
    (hj : q.toNat + 0x104 ≤ j) : LiqQ (M.write j bs) q l :=
  ⟨by rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h.eq]⟩

/-- **What the call reads from `LiqQ`**: a read of at least `0x104` bytes at `q` carries `l` as its
word `7`. -/
theorem LiqQ.calldata {M : Memory} {q l : U256} {n : Nat} (h : LiqQ M q l) (hn : 0x104 ≤ n) :
    calldataWord (M.read q.toNat n).1 7 = l.toNat := by
  rw [calldataWord_of_read _ 7 (by omega), show q.toNat + (4 + 32 * 7) = q.toNat + 0xe4 from rfl, h.eq]

/-- **The tick range in the parameter words**: the words at `p` and `p + 0x20`. -/
structure TickP (M : Memory) (p t0 t1 : U256) : Prop where
  lo : M.wordAt p.toNat = t0
  hi : M.wordAt (p.toNat + 32) = t1

/-- A write at or above `p + 0x40` keeps `TickP`. -/
theorem TickP.write {M : Memory} {p t0 t1 : U256} {j : Nat} {bs : Bytes} (h : TickP M p t0 t1)
    (hj : p.toNat + 64 ≤ j) : TickP (M.write j bs) p t0 t1 :=
  ⟨by rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h.lo],
    by rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h.hi]⟩

/-- **The tick range in the call's data**: the call's words `5` and `6` (at `q + 0xa4`, `q + 0xc4`). -/
structure TickQ (M : Memory) (q t0 t1 : U256) : Prop where
  lo : M.wordAt (q.toNat + 0xa4) = t0
  hi : M.wordAt (q.toNat + 0xc4) = t1

/-- A write at or above `q + 0xe4` keeps `TickQ`. -/
theorem TickQ.write {M : Memory} {q t0 t1 : U256} {j : Nat} {bs : Bytes} (h : TickQ M q t0 t1)
    (hj : q.toNat + 0xe4 ≤ j) : TickQ (M.write j bs) q t0 t1 :=
  ⟨by rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h.lo],
    by rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h.hi]⟩

/-- **What the call reads from `TickQ`**: a read of at least `0xe4` bytes at `q` carries `t0` and
`t1` as its words `5` and `6`. -/
theorem TickQ.calldata {M : Memory} {q t0 t1 : U256} {n : Nat} (h : TickQ M q t0 t1) (hn : 0xe4 ≤ n) :
    calldataWord (M.read q.toNat n).1 5 = t0.toNat ∧ calldataWord (M.read q.toNat n).1 6 = t1.toNat := by
  rw [calldataWord_of_read _ 5 (by omega), calldataWord_of_read _ 6 (by omega),
    show q.toNat + (4 + 32 * 5) = q.toNat + 0xa4 from rfl, show q.toNat + (4 + 32 * 6) = q.toNat + 0xc4 from rfl,
    h.lo, h.hi]
  exact ⟨rfl, rfl⟩

/-- **The hook data's length in the call's data**: the call's word `10` (at `q + 0x144`). -/
structure LenQ (M : Memory) (q n : U256) : Prop where
  eq : M.wordAt (q.toNat + 0x144) = n

/-- The length's write to `q + 0x144` gives `LenQ`. -/
theorem LenQ.copy {M : Memory} {q n : U256} {j : Nat} (hj : j = q.toNat + 0x144) :
    LenQ (M.write j n.toBytes) q n := by
  subst hj
  exact ⟨Memory.wordAt_write_self _ _ _⟩

/-- A write at or above `q + 0x164` keeps `LenQ`. -/
theorem LenQ.write {M : Memory} {q n : U256} {j : Nat} {bs : Bytes} (h : LenQ M q n)
    (hj : q.toNat + 0x164 ≤ j) : LenQ (M.write j bs) q n :=
  ⟨by rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h.eq]⟩

/-- **What the call reads from `LenQ`**: a read of at least `0x164` bytes at `q` carries `n` as its
word `10`. -/
theorem LenQ.calldata {M : Memory} {q n : U256} {m : Nat} (h : LenQ M q n) (hm : 0x164 ≤ m) :
    calldataWord (M.read q.toNat m).1 10 = n.toNat := by
  rw [calldataWord_of_read _ 10 (by omega), show q.toNat + (4 + 32 * 10) = q.toNat + 0x144 from rfl, h.eq]

/-- **The hook data's bytes in the call's data**: the bytes `d` at `q + 0x164`. -/
structure DataQ (M : Memory) (q : U256) (d : Bytes) : Prop where
  eq : (M.read (q.toNat + 0x164) d.length).1 = d

/-- The bytes' copy to `q + 0x164` gives `DataQ`. -/
theorem DataQ.copy {M : Memory} {q : U256} {d : Bytes} {j : Nat} (hj : j = q.toNat + 0x164) :
    DataQ (M.write j d) q d := by
  subst hj
  exact ⟨Memory.read_write_exact _ _ _⟩

/-- A write at or above the bytes' end keeps `DataQ`. -/
theorem DataQ.write {M : Memory} {q : U256} {d : Bytes} {j : Nat} {bs : Bytes} (h : DataQ M q d)
    (hj : q.toNat + 0x164 + d.length ≤ j) : DataQ (M.write j bs) q d :=
  ⟨by rw [Memory.read_write_above _ _ hj, h.eq]⟩

/-- **What the call reads from `DataQ`**: a read at `q` reaching past the bytes carries them at its
byte `0x164`. -/
theorem DataQ.calldata {M : Memory} {q : U256} {d : Bytes} {m : Nat} (h : DataQ M q d)
    (hm : 0x164 + d.length ≤ m) : ((M.read q.toNat m).1.drop 0x164).take d.length = d := by
  have split : (M.read q.toNat m).1 = (M.read q.toNat 0x164).1 ++
      ((M.read (q.toNat + 0x164) d.length).1 ++
        (M.read (q.toNat + 0x164 + d.length) (m - (0x164 + d.length))).1) := by
    rw [← Memory.read_append, ← Memory.read_append, show 0x164 + (d.length + (m - (0x164 + d.length))) = m
      from by omega]
  rw [split, List.drop_left' (Memory.read_length _ _ _), h.eq, List.take_left]

/-! #### The call's data, every byte -/

/-- A word write elsewhere keeps a word. -/
theorem wordAt_write_ne (m : Memory) {i j : Nat} (v : U256) (h : i + 32 ≤ j ∨ j + 32 ≤ i) :
    (m.write j v.toBytes).wordAt i = m.wordAt i :=
  Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)

/-- **Words laid at `a + 32 i` read back as their bytes.** -/
theorem read_words (M : Memory) : ∀ (ws : List U256) (a : Nat),
    (∀ i (h : i < ws.length), M.wordAt (a + 32 * i) = ws[i]) →
    (M.read a (32 * ws.length)).1 = (ws.map U256.toBytes).flatten
  | [], a, _ => List.eq_nil_of_length_eq_zero (Memory.read_length _ _ _)
  | w :: ws, a, h => by
    have h0 := h 0 (by simp only [List.length_cons]; omega)
    rw [Nat.mul_zero, Nat.add_zero] at h0
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm (32 * _) 32, Memory.read_append,
      Memory.read_wordAt_bytes, h0, read_words M ws (a + 32) (fun i hi => by
        have hi' := h (i + 1) (by simp only [List.length_cons]; omega)
        rw [show a + 32 * (i + 1) = a + 32 + 32 * i by omega] at hi'
        exact hi'), List.map_cons, List.flatten_cons]
    rfl

/-- **The bytes of the manager's `modifyLiquidity` call**, as `_modifyLiquidity` encodes them: the
selector, the five pool-key words `key`, the ticks `t0`, `t1`, the liquidity change `l`, the salt
`s`, the hook data's offset `0x140`, its length, the hook data `d` and zero padding to a word. -/
def callBytes (key : List U256) (t0 t1 l s : U256) (d : Bytes) : Bytes :=
  selBytes ++ ((key ++ [t0, t1, l, s, Bytes.toU256 [1, 64]]).map U256.toBytes).flatten ++
    (Nat.toU256 d.length).toBytes ++ d ++ List.replicate ((32 - d.length % 32) % 32) 0

/-- A tick word of the call: `SIGNEXTEND 2` twice of the record word `I` shifted right by `sh`. -/
def tickWord (I : U256) (sh : Nat) : U256 :=
  (Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> sh))

/-- The address mask `2^160 - 1`, as the encoder at `0x43f9` computes it. -/
def mask160 : U256 := Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]

/-- **The pool-key words the encoder at `0x43f9` writes from the key in memory at `kp`**: the two
currencies and the hook masked to addresses, the fee to 24 bits, the tick spacing sign-extended. -/
def keyAt (M : Memory) (kp : U256) : List U256 :=
  [(M.wordAt kp.toNat).and mask160, (M.wordAt (kp.toNat + 32)).and mask160,
    (M.wordAt (kp.toNat + 64)).and (Bytes.toU256 [255, 255, 255]),
    (Bytes.toU256 [2]).signextend (M.wordAt (kp.toNat + 96)), (M.wordAt (kp.toNat + 128)).and mask160]

/-- **The pool key in memory at `kp` lies below the free pointer**, above the scratch words. -/
def KeyBelow (M : Memory) (kp : U256) : Prop :=
  0x60 ≤ kp.toNat ∧ kp.toNat + 0xa0 ≤ (M.wordAt 0x40).toNat

/-- **The pool-key words of the call, from the running account's storage `st`**: the encoder's words
(`keyAt`) of the key the position read at `0x2669` lays from the three storage words at the record
`info`'s key slot (`PosKeyMem`). -/
def keyWords (st : U256 → U256) (info : U256) : List U256 :=
  [((st (keySlot info)).and mask160).and mask160,
    ((st (keySlot info + Bytes.toU256 [1])).and mask160).and mask160,
    (((st (keySlot info + Bytes.toU256 [1])) >>> (Bytes.toU256 [160]).toNat).and
      (Bytes.toU256 [255, 255, 255])).and (Bytes.toU256 [255, 255, 255]),
    (Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend
      ((st (keySlot info + Bytes.toU256 [1])) >>> (Bytes.toU256 [184]).toNat))),
    (mask160.and (mask160.and (st (keySlot info + Bytes.toU256 [2])))).and mask160]

/-- The encoder's words of the key the position read lays are `keyWords`. -/
theorem keyAt_posKeyMem {M : Memory} {x info : U256} {st : U256 → U256} (h : PosKeyMem M x st info) :
    keyAt M x = keyWords st info := by
  unfold keyAt keyWords
  rw [h.w0, h.w1, h.w2, h.w3, h.w4]
  rfl

/-- **The bytes of the increase's or decrease's call for token `t`, from the running account's
storage `st`**: `callBytes` over the key words filed under the token's record (`keyWords`), the
record's two ticks, the liquidity change `liq`, the token as salt and the hook data `d`. -/
def posmCall (st : U256 → U256) (t liq : U256) (d : Bytes) : Bytes :=
  callBytes (keyWords st (st (keccakTwoWords t (Bytes.toU256 [9]))))
    (tickWord (st (keccakTwoWords t (Bytes.toU256 [9]))) (Bytes.toU256 [8]).toNat)
    (tickWord (st (keccakTwoWords t (Bytes.toU256 [9]))) (Bytes.toU256 [32]).toNat) liq t d

/-- **The node of `F` where the position read at `0x2669` starts, for token `t`**: on `F`'s spine,
in `F`'s context, with `t` on top of the stack. The increase's and decrease's call reads its key and
ticks from the storage of this node's world (`posmCall`). -/
def PosmKeyAt (F y : Frame.Run.Node) (t : U256) : Prop :=
  y ∈ Frame.Run.spine F.run ∧ y.start.pc = 0x2669 ∧ y.start.context = F.start.context ∧
    y.start.state.stack.head? = some t

/-- A word write at or above `kp + 0xa0`, or in the words `0x40`–`0x5f`, keeps `keyAt`. -/
theorem keyAt_write {M : Memory} {kp : U256} {j : Nat} (v : U256) (hk : 0x60 ≤ kp.toNat)
    (hj : kp.toNat + 0xa0 ≤ j ∨ j + 32 ≤ 0x60) : keyAt (M.write j v.toBytes) kp = keyAt M kp := by
  unfold keyAt
  rw [wordAt_write_ne _ _ (by omega), wordAt_write_ne _ _ (by omega), wordAt_write_ne _ _ (by omega),
    wordAt_write_ne _ _ (by omega), wordAt_write_ne _ _ (by omega)]

/-- **The pool-key words in the call's data**: words `0`–`4` (at `q + 4`). -/
structure KeyQ (M : Memory) (q : U256) (key : List U256) : Prop where
  len : key.length = 5
  eq : ∀ i (h : i < key.length), M.wordAt (q.toNat + 4 + 32 * i) = key[i]

/-- A word write read back where it was written. -/
theorem wordAt_write_eq (m : Memory) {i j : Nat} (v : U256) (h : i = j) :
    (m.write j v.toBytes).wordAt i = v := by
  subst h
  exact Memory.wordAt_write_self _ _ _

/-- The `n` words of memory from `a`. -/
def wordsAt (M : Memory) (a n : Nat) : List U256 := (List.range n).map fun i => M.wordAt (a + 32 * i)

/-- The five words at `q + 4` are the key words of `KeyQ`. -/
theorem KeyQ.self (M : Memory) (q : U256) : KeyQ M q (wordsAt M (q.toNat + 4) 5) :=
  ⟨by simp only [wordsAt, List.length_map, List.length_range], fun i hi => by
    simp only [wordsAt, List.getElem_map, List.getElem_range]⟩

/-- `KeyQ` fixes the key words. -/
theorem KeyQ.eq_wordsAt {M : Memory} {q : U256} {key : List U256} (h : KeyQ M q key) :
    key = wordsAt M (q.toNat + 4) 5 := by
  apply List.ext_getElem (by simp only [h.len, wordsAt, List.length_map, List.length_range])
  intro i h1 _
  rw [← h.eq i h1]
  simp only [wordsAt, List.getElem_map, List.getElem_range]

/-- A write at or above `q + 0xa4` keeps `KeyQ`. -/
theorem KeyQ.write {M : Memory} {q : U256} {key : List U256} {j : Nat} {bs : Bytes} (h : KeyQ M q key)
    (hj : q.toNat + 0xa4 ≤ j) : KeyQ (M.write j bs) q key :=
  ⟨h.len, fun i hi => by
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by have := h.len; omega)), h.eq]⟩

/-- **The hook data's offset in the call's data**: word `9` (at `q + 0x124`) is `0x140`. -/
structure OffQ (M : Memory) (q : U256) : Prop where
  eq : M.wordAt (q.toNat + 0x124) = Bytes.toU256 [1, 64]

/-- A write at or above `q + 0x144` keeps `OffQ`. -/
theorem OffQ.write {M : Memory} {q : U256} {j : Nat} {bs : Bytes} (h : OffQ M q)
    (hj : q.toNat + 0x144 ≤ j) : OffQ (M.write j bs) q :=
  ⟨by rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h.eq]⟩

/-- **The zero word after the hook data** (at `q + 0x164 + n`). -/
structure PadQ (M : Memory) (q : U256) (n : Nat) : Prop where
  eq : (M.read (q.toNat + 0x164 + n) 32).1 = List.replicate 32 0

/-- The zero word's write gives `PadQ`. -/
theorem PadQ.zero {M : Memory} {q : U256} {n j : Nat} (hj : j = q.toNat + 0x164 + n) :
    PadQ (M.write j (Bytes.toU256 []).toBytes) q n := by
  subst hj
  exact ⟨(Memory.read_write_exact M _ (Bytes.toU256 []).toBytes).trans (by decide)⟩

/-- **The call's data, every byte**: a read at `q` of `0x164` bytes and the hook data rounded up to a
word, over the selector, the key words, the ticks, the liquidity change, the salt, the offset, the
length `n`, the hook data and the zero word after it, is `callBytes`. -/
theorem read_callBytes {M : Memory} {q : U256} {key : List U256} {t0 t1 l s n : U256} {d : Bytes}
    (sel : (M.read q.toNat 4).1 = selBytes) (kq : KeyQ M q key) (tq : TickQ M q t0 t1)
    (lq : LiqQ M q l) (w8 : M.wordAt (q.toNat + 0x104) = s) (oq : OffQ M q) (ln : LenQ M q n)
    (dq : DataQ M q d) (dn : d.length = n.toNat) (pq : PadQ M q n.toNat) :
    (M.read q.toNat (0x164 + 32 * ((n.toNat + 31) / 32))).1 = callBytes key t0 t1 l s d := by
  obtain ⟨klen, kw⟩ := kq
  match key, klen, kw with
  | [k0, k1, k2, k3, k4], _, kw =>
  have hw : ∀ i (h : i < [k0, k1, k2, k3, k4, t0, t1, l, s, Bytes.toU256 [1, 64], n].length),
      M.wordAt (q.toNat + 4 + 32 * i) = [k0, k1, k2, k3, k4, t0, t1, l, s, Bytes.toU256 [1, 64], n][i] := by
    intro i hi
    match i, hi with
    | 0, _ => exact kw 0 (by simp only [List.length_cons, List.length_nil]; omega)
    | 1, _ => exact kw 1 (by simp only [List.length_cons, List.length_nil]; omega)
    | 2, _ => exact kw 2 (by simp only [List.length_cons, List.length_nil]; omega)
    | 3, _ => exact kw 3 (by simp only [List.length_cons, List.length_nil]; omega)
    | 4, _ => exact kw 4 (by simp only [List.length_cons, List.length_nil]; omega)
    | 5, _ => rw [show q.toNat + 4 + 32 * 5 = q.toNat + 0xa4 by omega]; exact tq.lo
    | 6, _ => rw [show q.toNat + 4 + 32 * 6 = q.toNat + 0xc4 by omega]; exact tq.hi
    | 7, _ => rw [show q.toNat + 4 + 32 * 7 = q.toNat + 0xe4 by omega]; exact lq.eq
    | 8, _ => rw [show q.toNat + 4 + 32 * 8 = q.toNat + 0x104 by omega]; exact w8
    | 9, _ => rw [show q.toNat + 4 + 32 * 9 = q.toNat + 0x124 by omega]; exact oq.eq
    | 10, _ => rw [show q.toNat + 4 + 32 * 10 = q.toNat + 0x144 by omega]; exact ln.eq
  have words := read_words M _ (q.toNat + 4) hw
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at words
  have hn : n = Nat.toU256 d.length := by rw [dn, toU256_toNat]
  have hp : (32 - d.length % 32) % 32 ≤ 32 := by omega
  have pad : (M.read (q.toNat + 0x164 + d.length) ((32 - d.length % 32) % 32)).1 =
      List.replicate ((32 - d.length % 32) % 32) 0 := by
    have split := Memory.read_append M (q.toNat + 0x164 + d.length) ((32 - d.length % 32) % 32)
      (32 - (32 - d.length % 32) % 32)
    rw [Nat.add_sub_cancel' hp, dn, pq.eq] at split
    rw [dn]
    have e := congrArg (List.take ((32 - n.toNat % 32) % 32)) split
    rw [List.take_left' (Memory.read_length _ _ _), List.take_replicate,
      Nat.min_eq_left (by omega)] at e
    exact e.symm
  rw [show 0x164 + 32 * ((n.toNat + 31) / 32) =
      4 + (32 * 11 + (d.length + (32 - d.length % 32) % 32)) by omega,
    Memory.read_append, Memory.read_append, Memory.read_append, sel, words,
    show q.toNat + 4 + 32 * 11 = q.toNat + 0x164 by omega, dq.eq, pad]
  unfold callBytes
  rw [hn]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.cons_append,
    List.nil_append, List.append_nil, List.append_assoc]


/-- The allocation and the five writes preceding entry 310 supply the complete packet. -/
theorem preparedPacket {M M1 mem : Memory} {P Q0 kp info neg tok : U256}
    (lo : 0x80 ≤ P.toNat) (hi : P.toNat < 2 ^ 64) (hQ : Q0.toNat = P.toNat + 0x80)
    (e40 : M1.wordAt 0x40 = Q0) (e1 : KeyBelow M kp → keyAt M1 kp = keyAt M kp)
    (hP : M.wordAt 0x40 = P)
    (hm : mem.ByteEq (((((M1.write P.toNat
      ((Bytes.toU256 [2]).signextend (info >>> (Bytes.toU256 [8]).toNat)).toBytes).write
      (P + Bytes.toU256 [32]).toNat
      ((Bytes.toU256 [2]).signextend (info >>> (Bytes.toU256 [32]).toNat)).toBytes).write
      (P + Bytes.toU256 [64]).toNat neg.toBytes).write (P + Bytes.toU256 [96]).toNat tok.toBytes).write
      Q0.toNat (Bytes.toU256 [0x5a, 0x6b, 0xcf, 0xda, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).toBytes)) :
    ∃ M4, mem.ByteEq M4 ∧ Packet M4 Q0 P tok ∧
      LiqP M4 P neg ∧ TickP M4 P ((Bytes.toU256 [2]).signextend (info >>> (Bytes.toU256 [8]).toNat))
        ((Bytes.toU256 [2]).signextend (info >>> (Bytes.toU256 [32]).toNat)) ∧
      (KeyBelow M kp → keyAt M4 kp = keyAt M kp) := by
  have h96 : (P + Bytes.toU256 [96]).toNat = P.toNat + 96 := (fmp_add_ge lo hi (by decide)).2
  have h64 : (P + Bytes.toU256 [64]).toNat = P.toNat + 64 := (fmp_add_ge lo hi (by decide)).2
  have h32 : (P + Bytes.toU256 [32]).toNat = P.toNat + 32 := (fmp_add_ge lo hi (by decide)).2
  refine ⟨_, hm, ⟨selWord_read _ _, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h96, Memory.wordAt_write_self]
  · rw [wordAt40_write_base _ (by omega)]
    fmp_simp
    exact e40
  · constructor
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
      Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h64, Memory.wordAt_write_self]
  · constructor
    · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
        Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
        Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
        Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), Memory.wordAt_write_self]
    · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
        Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
        Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), h32, Memory.wordAt_write_self]
  · intro kb
    have kP : kp.toNat + 0xa0 ≤ P.toNat := hP ▸ kb.2
    rw [keyAt_write _ kb.1 ?_, keyAt_write _ kb.1 ?_, keyAt_write _ kb.1 ?_, keyAt_write _ kb.1 ?_,
      keyAt_write _ kb.1 ?_, e1 kb]
    all_goals (left; omega)

/-- The complete input to the manager call, including the caller's key when it is allocated. -/
def EncodedCall (F : Frame.Run.Node) (M : Memory) (kp info neg tok hoff hlen : U256)
    (M10 : Memory) (Q0 E : U256) : Prop :=
  ∀ cd : Bytes, cd = (M10.read Q0.toNat (E - Q0).toNat).1 →
      calldataSelector cd = V4.selModifyLiquidity ∧ calldataWord cd 7 = neg.toNat ∧
      calldataWord cd 8 = tok.toNat ∧ calldataWord cd 10 = hlen.toNat ∧
      (cd.drop 0x164).take hlen.toNat = F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0 ∧
      calldataWord cd 5 = (tickWord info (Bytes.toU256 [8]).toNat).toNat ∧
      calldataWord cd 6 = (tickWord info (Bytes.toU256 [32]).toNat).toNat ∧
      (∃ key, cd = callBytes key (tickWord info (Bytes.toU256 [8]).toNat)
          (tickWord info (Bytes.toU256 [32]).toNat) neg tok (F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0) ∧
        (KeyBelow M kp → key = keyAt M kp))

/-- Entry 310 shared by modify and burn, through its return to either call site. -/
theorem encode310 {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
    {nx : Frame.Run.Node} {ek : Option Frame.Run.Node} {M M4 : Memory} {W : World}
    {P Q0 kp info neg tok hoff hlen ret : U256} {rest : List U256}
    (len : hlen.toNat < 2 ^ 64) (lo : 0x80 ≤ P.toNat) (hi : P.toNat < 2 ^ 64)
    (hQ : Q0.toNat = P.toNat + 0x80) (bound : Q0.toNat < 2 ^ 64)
    (pk : Packet M4 Q0 P tok) (lq : LiqP M4 P neg)
    (tp : TickP M4 P ((Bytes.toU256 [2]).signextend (info >>> (Bytes.toU256 [8]).toNat))
        ((Bytes.toU256 [2]).signextend (info >>> (Bytes.toU256 [32]).toNat)))
    (e4 : KeyBelow M kp → keyAt M4 kp = keyAt M kp) (hP : M.wordAt 0x40 = P)
    (hs : SFunc.RunPrefix cert nx t_43f9_c310 ek) (hc : nx.start.context = F.start.context)
    (hst : nx.start.state.stack = (Q0 + Bytes.toU256 [4]) :: kp :: P :: hoff :: hlen :: ret :: rest)
    (hm : nx.start.state.memory.ByteEq M4) (hw : nx.start.state.world = W)
    (k : ∀ mid (E : U256) (M10 : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = E :: rest → mid.start.state.memory.ByteEq M10 → mid.start.state.world = W →
      EncodedCall F M kp info neg tok hoff hlen M10 Q0 E →
      (∀ bytes : Bytes, FmpOk (M10.write Q0.toNat bytes)) → SAhead F g S C mid none) :
    SAhead F g S C nx ek := by
  have h4 : (Q0 + Bytes.toU256 [4]).toNat = Q0.toNat + 4 := toNat_add_small (by
    rw [show (Bytes.toU256 [4]).toNat = 4 from rfl]; omega)
  generalize Q0 + Bytes.toU256 [4] = Q at hst h4
  show SAhead F g S C nx ek
  dsimp only [t_43f9_c310] at hs
  step_spine_all
  obtain ⟨M5, hm, pk, lq, tp, kq5⟩ : ∃ M5, nx.start.state.memory.ByteEq M5 ∧ Packet M5 Q0 P tok ∧
      LiqP M5 P neg ∧ TickP M5 P ((Bytes.toU256 [2]).signextend (info >>> (Bytes.toU256 [8]).toNat))
        ((Bytes.toU256 [2]).signextend (info >>> (Bytes.toU256 [32]).toNat)) ∧
      (KeyBelow M kp → KeyQ M5 Q0 (keyAt M kp)) := ⟨_, hm, by
    repeat (first | refine Packet.write ?_ hQ lo ?_ | exact pk)
    all_goals first | omega | (rw [toNat_add_lt128 (by omega) (by decide)]; omega), by
    repeat (first | refine LiqP.write ?_ ?_ | exact lq)
    all_goals first | omega | (rw [toNat_add_lt128 (by omega) (by decide)]; omega), by
    repeat (first | refine TickP.write ?_ ?_ | exact tp)
    all_goals first | omega | (rw [toNat_add_lt128 (by omega) (by decide)]; omega), by
    intro kb
    have kP : kp.toNat + 0xa0 ≤ P.toNat := hP ▸ kb.2
    have k32 : (kp + Bytes.toU256 [32]).toNat = kp.toNat + 32 := by
      rw [toNat_add_lt128 (by omega) (by decide), c32]
    have k64 : (kp + Bytes.toU256 [64]).toNat = kp.toNat + 64 := by
      rw [toNat_add_lt128 (by omega) (by decide), c64]
    have k96 : (kp + Bytes.toU256 [96]).toNat = kp.toNat + 96 := by
      rw [toNat_add_lt128 (by omega) (by decide), c96]
    have k128 : (kp + Bytes.toU256 [128]).toNat = kp.toNat + 128 := by
      rw [toNat_add_lt128 (by omega) (by decide), c128]
    have q32 : (Q + Bytes.toU256 [32]).toNat = Q0.toNat + 4 + 32 := by idx_arith
    have q64 : (Q + Bytes.toU256 [64]).toNat = Q0.toNat + 4 + 64 := by idx_arith
    have q96 : (Q + Bytes.toU256 [96]).toNat = Q0.toNat + 4 + 96 := by idx_arith
    have q128 : (Q + Bytes.toU256 [128]).toNat = Q0.toNat + 4 + 128 := by idx_arith
    rw [← e4 kb]
    simp only [k32, k64, k96, k128, q32, q64, q96, q128, h4]
    refine ⟨rfl, fun i hi => ?_⟩
    match i, hi with
    | 0, _ => simp (disch := omega) only [wordAt_write_ne, wordAt_write_eq]; rfl
    | 1, _ => simp (disch := omega) only [wordAt_write_ne, wordAt_write_eq]; rfl
    | 2, _ => simp (disch := omega) only [wordAt_write_ne, wordAt_write_eq]; rfl
    | 3, _ => simp (disch := omega) only [wordAt_write_ne, wordAt_write_eq]; rfl
    | 4, _ => simp (disch := omega) only [wordAt_write_ne, wordAt_write_eq]; rfl⟩
  have kc : KeyBelow M kp → wordsAt M5 (Q0.toNat + 4) 5 = keyAt M kp := fun kb => (kq5 kb).eq_wordsAt.symm
  have kq := KeyQ.self M5 Q0
  simp only [List.set] at hst
  clear * - len hs hc hst hm hw k lo hi hQ bound pk lq h4 tp kq kc
  refine SAhead.enterCall (show cert.prog[318]? = some t_444a_c318 from rfl) hs hc hst hm hw ?_
  intro nx ek'' _ _ hs hc hst hm hw cont'
  dsimp only [t_444a_c318] at hs
  iterate 26 step_spine
  have t1v : ∀ a, (M5.write (Q + Bytes.toU256 [160]).toNat a).wordAt (P + Bytes.toU256 [32]).toNat =
      ((Bytes.toU256 [2]).signextend (info >>> (Bytes.toU256 [32]).toNat)) := by
    intro a
    rw [toNat_add_lt128 (x := P) (by omega) (by decide)]
    exact (tp.write (by idx_arith)).hi
  rw [tp.lo] at hst hm
  rw [t1v] at hst hm
  clear t1v
  have liqv : ∀ a b, ((M5.write (Q + Bytes.toU256 [160]).toNat a).write (Q + Bytes.toU256 [192]).toNat
      b).wordAt (P + Bytes.toU256 [64]).toNat = neg := by
    intro a b
    rw [toNat_add_lt128 (x := P) (by omega) (by decide)]
    exact ((lq.write (by idx_arith)).write (by idx_arith)).eq
  rw [liqv] at hst
  clear liqv
  have q160 : (Q + Bytes.toU256 [160]).toNat = Q0.toNat + 0xa4 := by idx_arith
  have q192 : (Q + Bytes.toU256 [192]).toNat = Q0.toNat + 0xc4 := by idx_arith
  obtain ⟨M6, hm, pk, lq, tq, kq⟩ : ∃ M6, nx.start.state.memory.ByteEq M6 ∧ Packet M6 Q0 P tok ∧
      LiqP M6 P neg ∧ TickQ M6 Q0 (tickWord info (Bytes.toU256 [8]).toNat)
        (tickWord info (Bytes.toU256 [32]).toNat) ∧ KeyQ M6 Q0 (wordsAt M5 (Q0.toNat + 4) 5) := ⟨_, hm, by
    repeat (first | refine Packet.write ?_ hQ lo ?_ | exact pk)
    all_goals omega, by
    repeat (first | refine LiqP.write ?_ ?_ | exact lq)
    all_goals omega, by
    constructor
    · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), ← q160, Memory.wordAt_write_self]
      rfl
    · rw [← q192, Memory.wordAt_write_self]
      rfl, by
    repeat (first | refine KeyQ.write ?_ ?_ | exact kq)
    all_goals omega⟩
  clear * - len hs hc hst hm hw k lo hi hQ bound pk lq h4 cont' tq kq kc
  have : SpineStep (fun nx ek'' => SAhead F g S C nx ek'') := inferInstanceAs (SpineStep (SAhead F g S C))
  have : SpineCut (fun nx ek'' => SAhead F g S C nx ek'') := inferInstanceAs (SpineCut (SAhead F g S C))
  step_spine_all
  have salt : ∀ bs, (M6.write (Q + Bytes.toU256 [224]).toNat bs).wordAt (P + Bytes.toU256 [96]).toNat = tok := by
    intro bs
    rw [toNat_add_lt128 (x := P) (by omega) (by decide)]
    exact (pk.write (j := (Q + Bytes.toU256 [224]).toNat) (bs := bs) hQ lo
      (by rw [toNat_add_lt128 (by omega) (by decide)]; omega)).2.1
  rw [salt] at hm
  obtain ⟨M7, hm, pk, lq, tq, kq, oq⟩ : ∃ M7, nx.start.state.memory.ByteEq M7 ∧ Packet2 M7 Q0 tok ∧
      LiqQ M7 Q0 neg ∧ TickQ M7 Q0 (tickWord info (Bytes.toU256 [8]).toNat)
        (tickWord info (Bytes.toU256 [32]).toNat) ∧ KeyQ M7 Q0 (wordsAt M5 (Q0.toNat + 4) 5) ∧
      OffQ M7 Q0 := ⟨_, hm, by
    refine Packet2.write (Packet.copy (pk.write hQ lo ?_) lo hQ ?_) (by omega) ?_
    all_goals first | omega | idx_arith, by
    refine LiqQ.write (LiqQ.write (LiqQ.copy ?_) ?_) ?_
    all_goals first | omega | idx_arith, by
    repeat (first | refine TickQ.write ?_ ?_ | exact tq)
    all_goals first | omega | idx_arith, by
    repeat (first | refine KeyQ.write ?_ ?_ | exact kq)
    all_goals first | omega | idx_arith, ⟨wordAt_write_eq _ _ (by idx_arith)⟩⟩
  simp only [List.set] at hst
  clear * - len hs hc hst hm hw k lo hi hQ bound pk lq h4 cont' tq kq kc oq
  refine cpsPre_jump (show cert.prog[166]? = some t_23c0_c166 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_23c0_c166] at hs
  step_spine_all
  simp only [List.set] at hst
  have hH : (Q + Bytes.toU256 [1, 64]).toNat = Q0.toNat + 0x144 := by
    rw [toNat_add_lt128 (by omega) (by decide), c1_64]
    omega
  generalize Q + Bytes.toU256 [1, 64] = H at hst hm hH
  obtain ⟨M8, hm, pk, lq, ln, tq, kq, oq⟩ : ∃ M8, nx.start.state.memory.ByteEq M8 ∧ Packet2 M8 Q0 tok ∧
      LiqQ M8 Q0 neg ∧ LenQ M8 Q0 hlen ∧ TickQ M8 Q0 (tickWord info (Bytes.toU256 [8]).toNat)
        (tickWord info (Bytes.toU256 [32]).toNat) ∧ KeyQ M8 Q0 (wordsAt M5 (Q0.toNat + 4) 5) ∧
      OffQ M8 Q0 :=
    ⟨_, hm, pk.write (by omega) (by omega), lq.write (by omega), LenQ.copy hH, tq.write (by omega),
      kq.write (by omega), oq.write (by omega)⟩
  have hH32 : (H + Bytes.toU256 [32]).toNat = Q0.toNat + 0x164 := by
    rw [toNat_add_lt128 (by omega) (by decide), c32]
    omega
  refine cpsPre_calldatacopy (R := SAhead F g S C) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  obtain ⟨M9, hm, pk, lq, ln, dq, tq, kq, oq⟩ : ∃ M9, nx.start.state.memory.ByteEq M9 ∧ Packet2 M9 Q0 tok ∧
      LiqQ M9 Q0 neg ∧ LenQ M9 Q0 hlen ∧
      DataQ M9 Q0 (F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0) ∧
      TickQ M9 Q0 (tickWord info (Bytes.toU256 [8]).toNat) (tickWord info (Bytes.toU256 [32]).toNat) ∧
      KeyQ M9 Q0 (wordsAt M5 (Q0.toNat + 4) 5) ∧ OffQ M9 Q0 :=
    ⟨_, hm, pk.write (by omega) (by omega), lq.write (by omega), ln.write (by omega), DataQ.copy hH32,
      tq.write (by omega), kq.write (by omega), oq.write (by omega)⟩
  clear * - len hs hc hst hm hw k lo hi hQ bound pk lq ln dq h4 cont' hH hH32 tq kq kc oq
  step_spine_all
  have hHx : (H + hlen).toNat = H.toNat + hlen.toNat := toNat_add_lt128 (by omega) (by omega)
  obtain ⟨M10, hm, pk, lq, ln, dq, tq, kq, oq, pq⟩ : ∃ M10, nx.start.state.memory.ByteEq M10 ∧
      Packet2 M10 Q0 tok ∧ LiqQ M10 Q0 neg ∧ LenQ M10 Q0 hlen ∧
      DataQ M10 Q0 (F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0) ∧
      TickQ M10 Q0 (tickWord info (Bytes.toU256 [8]).toNat) (tickWord info (Bytes.toU256 [32]).toNat) ∧
      KeyQ M10 Q0 (wordsAt M5 (Q0.toNat + 4) 5) ∧ OffQ M10 Q0 ∧ PadQ M10 Q0 hlen.toNat :=
    ⟨_, hm, pk.write (by omega) (by rw [toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega),
      lq.write (by rw [toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega),
      ln.write (by rw [toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega),
      dq.write (by rw [sliceD_length, toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega),
      tq.write (by rw [toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega),
      kq.write (by rw [toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega),
      oq.write (by rw [toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega),
      PadQ.zero (by rw [toNat_add_lt128 (by omega) (by decide), hHx, c32]; omega)⟩
  have hE : Q0.toNat + 0x124 ≤ ((hlen + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 224]) + H + Bytes.toU256 [32]).toNat ∧
      ((hlen + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      224]) + H + Bytes.toU256 [32]).toNat < 2 ^ 128 ∧
      Q0.toNat + 0x164 + hlen.toNat ≤ ((hlen + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 224]) + H + Bytes.toU256 [32]).toNat ∧
      ((hlen + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 224]) + H + Bytes.toU256 [32]).toNat =
        Q0.toNat + 0x164 + 32 * ((hlen.toNat + 31) / 32) := by
    have h31 : (hlen + Bytes.toU256 [31]).toNat = hlen.toNat + 31 := by
      rw [toNat_add_lt128 (by omega) (by decide), c31]
    have hr := and_toNat_le (hlen + Bytes.toU256 [31]) (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 224])
    have hrlo : ((hlen + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 224])).toNat = 32 * ((hlen.toNat + 31) / 32) := by
      rw [U256.toNat_and, h31]
      exact ModifyCallHead.and_mask32 _ (by omega)
    rw [h31] at hr
    generalize ((hlen + Bytes.toU256 [31]).and _) = r at hr hrlo ⊢
    have h2 : (r + H).toNat = r.toNat + H.toNat := toNat_add_lt128 (by omega) (by omega)
    rw [toNat_add_lt128 (by omega) (by decide), h2, c32]
    omega
  generalize ((hlen + Bytes.toU256 [31]).and _) + H + Bytes.toU256 [32] = E at hst hE
  simp only [List.set] at hst
  clear * - hs hc hst hm hw k lo hi hQ bound pk lq ln dq cont' hE tq kq kc oq pq
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont' mid same
  clear cont' same
  show SAhead F g S C mid ek
  dsimp only [t_0339_c2] at hs
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have facts : ∀ cd : Bytes, cd = (M10.read Q0.toNat (E - Q0).toNat).1 →
      calldataSelector cd = V4.selModifyLiquidity ∧ calldataWord cd 7 = neg.toNat ∧
      calldataWord cd 8 = tok.toNat ∧ calldataWord cd 10 = hlen.toNat ∧
      (cd.drop 0x164).take hlen.toNat = F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0 ∧
      calldataWord cd 5 = (tickWord info (Bytes.toU256 [8]).toNat).toNat ∧
      calldataWord cd 6 = (tickWord info (Bytes.toU256 [32]).toNat).toNat ∧
      (∃ key, cd = callBytes key (tickWord info (Bytes.toU256 [8]).toNat)
          (tickWord info (Bytes.toU256 [32]).toNat) neg tok (F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0) ∧
        (KeyBelow M kp → key = keyAt M kp)) := by
    intro cd data
    have full : cd = callBytes (wordsAt M5 (Q0.toNat + 4) 5) (tickWord info (Bytes.toU256 [8]).toNat)
        (tickWord info (Bytes.toU256 [32]).toNat) neg tok (F.start.context.calldata.sliceD hoff.toNat hlen.toNat 0) := by
      rw [data, PoolManager.toNat_sub_of_le (by omega), hE.2.2.2]
      rw [show Q0.toNat + 0x164 + 32 * ((hlen.toNat + 31) / 32) - Q0.toNat =
        0x164 + 32 * ((hlen.toNat + 31) / 32) by omega]
      exact read_callBytes pk.1 kq tq lq pk.2.1 oq ln dq (sliceD_length _ _ _) pq
    have size : 0x124 ≤ (E - Q0).toNat := by rw [PoolManager.toNat_sub_of_le (by omega)]; omega
    obtain ⟨sel, word⟩ := pk.calldata size
    have liq := lq.calldata (le_trans (by decide) size)
    have hl := ln.calldata (n := hlen) (m := (E - Q0).toNat) (by
      rw [PoolManager.toNat_sub_of_le (by omega)]; omega)
    have hd := dq.calldata (m := (E - Q0).toNat) (by
      rw [sliceD_length, PoolManager.toNat_sub_of_le (by omega)]; omega)
    rw [sliceD_length] at hd
    obtain ⟨t5, t6⟩ := tq.calldata (n := (E - Q0).toNat) (le_trans (by decide) size)
    rw [← data] at sel word liq hl hd t5 t6
    exact ⟨sel, liq, word, hl, hd, t5, t6, _, full, kc⟩
  have f1 : ∀ bytes : Bytes, FmpOk (M10.write Q0.toNat bytes) := fun bytes => by
    rw [FmpOk, Memory.wordAt_fmp_write _ _ (by omega), pk.2.2]
    exact ⟨by omega, bound⟩
  exact k mid E M10 same hc hst hm hw facts f1

end Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall

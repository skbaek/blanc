import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerKit

/-! # The liquidity handlers' static helpers keep the free-memory pointer

Row B2f of goal `blanc-uniswap-line-v1`. The liquidity handlers read a position's key and record
(`0x2669`) and its liquidity (`0x2e68`, whose one message is a `STATICCALL` to the manager) before
they encode a call to the manager; the encoding needs the free-memory pointer afterwards (`FmpOk`).
This module walks both helpers from the check's node and shows that they keep `FmpOk`: every
pointer move is the allocator's, which never lowers it, and every word they write lies at or above
the pointer, or in the scratch words below `0x40`. The `STATICCALL`'s data begins with
`extsload`'s first byte `0x1e`, so the spawn meets any `SendsSafe` obligation
(`HandlerKit.SAhead.staticcallSafe`).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerFmp

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit

/-- A small offset from a valid free-memory pointer does not wrap and stays above `0x60`. -/
theorem fmp_add_ge {x c : U256} (lo : 0x80 ≤ x.toNat) (hi : x.toNat < 2 ^ 64) (hc : c.toNat < 2 ^ 64) :
    0x60 ≤ (x + c).toNat ∧ (x + c).toNat = x.toNat + c.toNat := by
  have e := toNat_add_small (x := x) (y := c) (by omega)
  exact ⟨by omega, e⟩

/-- A write at a small offset above a valid pointer keeps the word at `0x40`. -/
theorem wordAt40_write_add {M : Memory} {x c : U256} (bs : Bytes) (lo : 0x80 ≤ x.toNat)
    (hi : x.toNat < 2 ^ 64) (hc : c.toNat < 2 ^ 64) :
    (M.write (x + c).toNat bs).wordAt 0x40 = M.wordAt 0x40 :=
  Memory.wordAt_fmp_write M bs (fmp_add_ge lo hi hc).1

/-- `wordAt40_write_add` with the offset first. -/
theorem wordAt40_write_add' {M : Memory} {x c : U256} (bs : Bytes) (lo : 0x80 ≤ x.toNat)
    (hi : x.toNat < 2 ^ 64) (hc : c.toNat < 2 ^ 64) :
    (M.write (c + x).toNat bs).wordAt 0x40 = M.wordAt 0x40 := by
  rw [U256.add_comm]
  exact wordAt40_write_add bs lo hi hc

/-- A write at a valid pointer keeps the word at `0x40`. -/
theorem wordAt40_write_base {M : Memory} {x : U256} (bs : Bytes) (lo : 0x80 ≤ x.toNat) :
    (M.write x.toNat bs).wordAt 0x40 = M.wordAt 0x40 :=
  Memory.wordAt_fmp_write M bs (by omega)

/-- A scratch word below `0x40` keeps the word at `0x40`. -/
theorem wordAt40_write_low {M : Memory} (i : Nat) (v : U256) (h : i + 32 ≤ 0x40) :
    (M.write i v.toBytes).wordAt 0x40 = M.wordAt 0x40 :=
  Memory.wordAt_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint M i _ _ v.toBytes
    (Or.inl (by rw [U256.length_toBytes]; exact h)))

/-- `FmpOk` reads only the word at `0x40`. -/
theorem fmpOk_of_wordAt {M M' : Memory} (h : M'.wordAt 0x40 = M.wordAt 0x40) (fmp : FmpOk M) :
    FmpOk M' := by
  rw [FmpOk, h]
  exact fmp

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- The allocator's rounding mask, `~31`. -/
def roundMask : U256 :=
  Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 224]

/-- **The allocator at `0x06ae`, from the check's node**: it moves the free-memory pointer from `x` to
`x + ⌈y⌉₃₂` and reverts unless that is at least `x` and below `2^64`. -/
theorem allocS {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {x y ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_06ae_c118 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (n : U256), ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq (M.write 0x40 n.toBytes) → mid.start.state.world = W →
      x.toNat ≤ n.toNat → n.toNat < 2 ^ 64 → n = x + (y + Bytes.toU256 [31]).and roundMask →
      SAhead F g S C mid none) : SAhead F g S C nd ek := by
  dsimp only [t_06ae_c118] at hs
  step_spine_all
  simp only [List.set] at hst
  refine cpsPre_branchTo (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx fits hs hc hst hm hw
    clear * - k fits hs hc hst hm hw
    obtain ⟨high, wraps⟩ := PoolManager.u256_or_eq_zero_iff.mp fits
    have bound := PoolManager.toNat_lt_64_of_gtCheck_max64_eq_zero high
    have above := PoolManager.toNat_le_of_ltCheck_eq_zero wraps
    dsimp only [t_06eb_c118] at hs
    show SAhead F g S C nx ek
    step_spine_all
    refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    exact k mid _ same hc hst hm hw above bound rfl
  · intro nx g _ found hs _ _ _ _
    cases Option.some.inj (found.symm.trans (show cert.prog[6]? = some t_06a9_c6 from rfl))
    exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)

/-- **The five-word allocator at `0x068d`**: it moves the free-memory pointer from `x` to `x + 0xa0`
and reverts unless that is at least `x` and below `2^64`. -/
theorem alloc5S {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {x ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_068d_c226 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (n : U256), ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq (M.write 0x40 n.toBytes) → mid.start.state.world = W →
      x.toNat ≤ n.toNat → n.toNat < 2 ^ 64 → n = x + Bytes.toU256 [0xa0] →
      SAhead F g S C mid none) : SAhead F g S C nd ek := by
  dsimp only [t_068d_c226] at hs
  step_spine_all
  simp only [List.set] at hst
  refine cpsPre_branchTo (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx fits hs hc hst hm hw
    clear * - k fits hs hc hst hm hw
    obtain ⟨high, wraps⟩ := PoolManager.u256_or_eq_zero_iff.mp fits
    have bound := PoolManager.toNat_lt_64_of_gtCheck_max64_eq_zero high
    have above := PoolManager.toNat_le_of_ltCheck_eq_zero wraps
    dsimp only [t_06a5_c226] at hs
    show SAhead F g S C nx ek
    step_spine_all
    refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    exact k mid _ same hc hst hm hw above bound rfl
  · intro nx g _ found hs _ _ _ _
    cases Option.some.inj (found.symm.trans (show cert.prog[6]? = some t_06a9_c6 from rfl))
    exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)

/-- The simp set that reads the free-memory pointer through the writes of a walk. -/
macro "fmp_simp" : tactic =>
  `(tactic| simp (disch := first | assumption | decide | omega) only
    [wordAt40_write_add, wordAt40_write_add', wordAt40_write_base, wordAt40_write_low, Memory.wordAt_write_self])

/-- `fmp_simp` at a hypothesis. -/
macro "fmp_simp" " at " h:ident : tactic =>
  `(tactic| simp (disch := first | assumption | decide | omega) only
    [wordAt40_write_add, wordAt40_write_add', wordAt40_write_base, wordAt40_write_low, Memory.wordAt_write_self] at $h:ident)

/-- `fmpOk_of_wordAt` for the memory a walk's hypothesis names. -/
theorem fmpOk_carry {m M M0 : Memory} (_hm : m.ByteEq M) (h : M.wordAt 0x40 = M0.wordAt 0x40)
    (fmp : FmpOk M0) : FmpOk M :=
  fmpOk_of_wordAt h fmp

/-- The hash of a mapping key laid at the scratch words, as the walks' steps leave it. -/
theorem keccak_read_mapping (mem : Memory) (key base : U256) :
    keccakBytes ((((mem.write (Bytes.toU256 []).toNat key.toBytes).write (Bytes.toU256 [32]).toNat
      base.toBytes).read (Bytes.toU256 []).toNat 64).1) = keccakTwoWords key base := by
  show keccakBytes (((mem.write 0 key.toBytes).write 32 base.toBytes).read 0 64).1 = _
  rw [readMapping]
  rfl

/-- **The slot of the pool key a position record names** (`poolKeys[bytes25(info)]`): the record
word with its low seven bytes cleared, hashed with the mapping's base `0x0a`. -/
def keySlot (info : U256) : U256 :=
  keccakTwoWords ((Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0]).and info) (Bytes.toU256 [10])

/-- `keySlot`, as the walk's hash leaves it. -/
theorem keySlot_eq (info : U256) :
    keccakTwoWords ((Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0]).and info) (Bytes.toU256 [10]) = keySlot info := rfl

/-- **The five words of the pool key the read at `0x2669` lays at `x`**, from the storage words
`st` at the record `info`'s key slot, masked and sign-extended as the bytecode does (`0x26de`,
`0x271c`, `0x2726`, `0x2734`). -/
structure PosKeyMem (M : Memory) (x : U256) (st : U256 → U256) (info : U256) : Prop where
  w0 : M.wordAt x.toNat =
    (st (keySlot info)).and (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1])
  w1 : M.wordAt (x.toNat + 32) =
    (st (keySlot info + Bytes.toU256 [1])).and
      (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1])
  w2 : M.wordAt (x.toNat + 64) =
    ((st (keySlot info + Bytes.toU256 [1])) >>> (Bytes.toU256 [160]).toNat).and
      (Bytes.toU256 [255, 255, 255])
  w3 : M.wordAt (x.toNat + 96) =
    (Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend
      ((st (keySlot info + Bytes.toU256 [1])) >>> (Bytes.toU256 [184]).toNat))
  w4 : M.wordAt (x.toNat + 128) =
    (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]).and
      ((Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]).and
        (st (keySlot info + Bytes.toU256 [2])))

/-- The exact two scratch words read by the second mapping hash in the position reader. -/
def keyPre (info : U256) : Bytes :=
  ((Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0]).and info).toBytes ++ (Bytes.toU256 [10]).toBytes

/-- The frame hashed the pool-key preimage of this token's record in the given world. -/
def KeyHashed (F : Frame.Run.Node) (W : World) (tok : U256) : Prop :=
  keyPre (word F.start.context W (keccakTwoWords tok (Bytes.toU256 [9]))) ∈ hashed F

/-- **The position read at `0x2669`, with its values, from the check's node**: it keeps `FmpOk`; it
runs no store and no message. It returns the token's record word `info` (the running account's
storage at `keccak(tok, 9)`) and a pointer `x` to a fresh five-word block below the free-memory
pointer holding the pool key filed under the record's pool id (`PosKeyMem`). -/
theorem positionV {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {tok ret : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_2669_c160 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = tok :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (info x : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = info :: x :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      mid.start.state.world = W →
      info = word F.start.context W (keccakTwoWords tok (Bytes.toU256 [9])) →
      0x60 ≤ x.toNat → x.toNat + 0xa0 ≤ (M'.wordAt 0x40).toNat →
      KeyHashed F W tok → PosKeyMem M' x (word F.start.context W) info →
      SAhead F g S C mid none) : SAhead F g S C nd ek := by
  obtain ⟨lo, hi⟩ := fmp
  generalize hx : M.wordAt 0x40 = x at lo hi
  dsimp only [t_2669_c160] at hs
  step_spine_all
  clear * - k hs hc hst hm hw lo hi hx
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, hx] at hst
  refine SAhead.enterCall (show cert.prog[226]? = some t_068d_c226 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine alloc5S hs hc hst hm hw ?_
  intro mid n same hc hst hm hw above bound eq
  have hs := cont mid same
  clear cont same
  show SAhead F g S C mid ek
  dsimp only [t_2678_c160] at hs
  iterate 40 step_spine
  clear * - k hs hc hst hm hw lo hi hx above bound eq
  apply SAhead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw recorded
  rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, keccak_read_mapping] at recorded
  have seen : KeyHashed F W tok := recorded
  show SAhead F g S C nx ek
  step_spine_all
  clear * - k seen hs hc hst hm hw lo hi hx above bound eq
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  fmp_simp at hst
  simp only [List.set] at hst
  simp only [keccak_read_mapping, keySlot_eq] at hst hm
  generalize hI : (W.state.get F.start.context.recipient).storage.get
    (keccakTwoWords tok (Bytes.toU256 [9])) = info at hst hm
  have lo2 : 0x80 ≤ n.toNat := by omega
  obtain ⟨M2, hm, f2⟩ : ∃ M2, nx.start.state.memory.ByteEq M2 ∧ FmpOk M2 :=
    ⟨_, hm, fmpOk_of_wordAt (M := M.write 0x40 n.toBytes) (by fmp_simp) (FmpOk.set lo2 bound)⟩
  clear * - k seen hs hc hst hm hw f2 lo2 bound hI
  refine SAhead.enterCall (show cert.prog[226]? = some t_068d_c226 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine alloc5S hs hc hst hm hw ?_
  intro mid n2 same hc hst hm hw above2 bound2 eq2
  have hs := cont mid same
  clear cont same
  show SAhead F g S C mid ek
  dsimp only [t_26de_c160] at hs
  step_spine_all
  clear * - k seen hs hc hst hm hw f2 lo2 bound above2 bound2 eq2 hI
  refine cpsPre_jump (show cert.prog[227]? = some t_271c_c227 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_271c_c227] at hs
  show SAhead F g S C nx ek
  step_spine_all
  clear * - k seen hs hc hst hm hw f2 lo2 bound above2 bound2 eq2 hI
  refine SAhead.enterCall (show cert.prog[258]? = some t_2726_c258 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_2726_c258] at hs
  show SAhead F g S C nx ek'
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  clear cont same
  show SAhead F g S C mid ek
  dsimp only [t_2734_c227] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[259]? = some t_2744_c259 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_2744_c259] at hs
  show SAhead F g S C nx ek
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  clear * - k seen same hc hst hm hw f2 lo2 bound above2 bound2 eq2 hI
  simp only [List.set] at hst
  have hn : n.toNat < 2 ^ 64 := by omega
  have en2 : n2.toNat = n.toNat + 160 := by
    rw [eq2]
    exact (fmp_add_ge lo2 hn (by decide)).2
  refine k mid _ _ _ same hc hst hm (fmpOk_of_wordAt (M := M2.write 0x40 n2.toBytes) (by fmp_simp)
    (FmpOk.set (by omega) bound2)) hw hI.symm (by omega) (by fmp_simp; omega) seen ?_
  rw [(fmp_add_ge lo2 hn (c := Bytes.toU256 [32]) (by decide)).2,
    (fmp_add_ge lo2 hn (c := Bytes.toU256 [64]) (by decide)).2,
    (fmp_add_ge lo2 hn (c := Bytes.toU256 [96]) (by decide)).2,
    (fmp_add_ge lo2 hn (c := Bytes.toU256 [128]) (by decide)).2,
    show (Bytes.toU256 [32]).toNat = 32 from rfl, show (Bytes.toU256 [64]).toNat = 64 from rfl,
    show (Bytes.toU256 [96]).toNat = 96 from rfl, show (Bytes.toU256 [128]).toNat = 128 from rfl]
  constructor <;>
    simp (disch := first | (rw [U256.length_toBytes]; omega) | omega) only
      [Memory.wordAt_write_disjoint, Memory.wordAt_write_self] <;> rfl

/-- **The position read at `0x2669`, from the check's node**: it keeps `FmpOk`; it runs no store and
no message. (`positionV` with its values.) -/
theorem positionS {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {tok ret : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_2669_c160 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = tok :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (a b : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = a :: b :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      SAhead F g S C mid none) : SAhead F g S C nd ek :=
  positionV fmp hs hc hst hm hw fun mid _ _ _ same hc hst hm f _ _ _ _ _ _ => k mid _ _ _ same hc hst hm f

/-- The word decoder at `0x2f8d`, from the check's node: it reads one word of memory or reverts. -/
theorem decodeWordS {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext}
    {M : Memory} {W : World} {a b ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_2f8d_c142 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: b :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (v : U256), ek = some mid → mid.start.context = ctx → mid.start.state.stack = v :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → SAhead F g S C mid none) :
    SAhead F g S C nd ek := by
  dsimp only [t_2f8d_c142] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    show SAhead F g S C nx ek
    step_spine_all
    refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    exact k mid _ same hc hst hm hw
  · intro nx _ hs _ _ _ _
    exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)

/-- **The liquidity read at `0x2e68`, from the check's node**: it keeps `FmpOk` and the
previously allocated bytes, including any pool key below the pointer. Its one message is
a static call of the manager's `extsload` (`0x1e2eaeaf`), whose data begins with `0x1e`. -/
theorem liquidityS {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {a1 a2 a3 a4 ret : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (safe : SendsSafe C) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_2e68_c161 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a1 :: a2 :: a3 :: a4 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (v : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = v :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      AllocatedMemoryKept M M' → SAhead F g S C mid none) : SAhead F g S C nd ek := by
  obtain ⟨lo, hi⟩ := fmp
  generalize hx : M.wordAt 0x40 = x at lo hi
  dsimp only [t_2e68_c161] at hs
  step_spine_all
  apply cpsPre_contextWord (by decide) (word := fun cx => cx.recipient.toU256) step_address hs hc hst hm hw
  intro nx hs hc hst hm hw
  show SAhead F g S C nx ek
  step_spine_all
  clear * - rules safe k hs hc hst hm hw lo hi hx
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, hx] at hst hm
  obtain ⟨M1, hm, e1, b1⟩ : ∃ M1, nx.start.state.memory.ByteEq M1 ∧ M1.wordAt 0x40 = x ∧
      AllocatedMemoryKept M M1 := by
    refine ⟨_, hm, by fmp_simp; exact hx, ?_⟩
    constructor
    · fmp_simp
      exact Nat.le_refl _
    · intro j _ high
      rw [hx] at high
      have off {c : U256} (small : c.toNat < 2 ^ 64) :
          (x + c).toNat = x.toNat + c.toNat := (fmp_add_ge lo hi small).2
      simp (disch := first | decide | omega) only [off, Memory.byteAt_write_of_lt]
  clear * - rules safe k hs hc hst hm hw lo hi e1 b1
  refine SAhead.enterCall (show cert.prog[228]? = some t_4bbf_c228 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_4bbf_c228] at hs
  show SAhead F g S C nx ek'
  step_spine_all
  clear * - rules safe k hs hc hst hm hw lo hi e1 cont b1
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, e1] at hst hm
  refine SAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek'' _ _ hs hc hst hm hw cont'
  refine allocS hs hc hst hm hw ?_
  intro mid n same hc hst hm hw above bound _
  have hs := cont' mid same
  clear cont' same
  show SAhead F g S C mid ek'
  dsimp only [t_2563_c228] at hs
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  clear cont same
  obtain ⟨M2, hm, e2, b2⟩ : ∃ M2, mid.start.state.memory.ByteEq M2 ∧ M2.wordAt 0x40 = n ∧
      AllocatedMemoryKept M M2 := by
    refine ⟨_, hm, by fmp_simp, b1.trans ?_⟩
    constructor
    · rw [e1]
      fmp_simp
      exact above
    · intro j low high
      rw [e1] at high
      rw [Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega),
        (fmp_add_ge lo hi (show (Bytes.toU256 [32]).toNat < 2 ^ 64 by decide)).2,
        (fmp_add_ge lo hi (show (Bytes.toU256 [64]).toNat < 2 ^ 64 by decide)).2]
      simp (disch := omega) only [Memory.byteAt_write_of_lt]
  have lo2 : 0x80 ≤ n.toNat := by omega
  clear * - rules safe k hs hc hst hm hw lo2 bound e2 b2
  show SAhead F g S C mid ek
  dsimp only [t_2ea3_c161] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs hc hst hm hw
    clear * - hs hc hst hm hw
    show SAhead F g S C nx ek
    dsimp only [t_2bd1_c161] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[230]? = some t_2b92_c230 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_2b92_c230] at hs
    show SAhead F g S C nx ek
    step_spine_all
    exact SAhead.drop (Ahead.last hs)
  intro nx _ hs hc hst hm hw
  clear * - rules safe k hs hc hst hm hw lo2 bound e2 b2
  show SAhead F g S C nx ek
  dsimp only [t_2eaf_c161] at hs
  step_spine_all
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, e2] at hst hm
  refine cpsPre_jump (show cert.prog[229]? = some t_0f89_c229 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_0f89_c229] at hs
  show SAhead F g S C nx ek
  step_spine_all
  refine SAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine allocS hs hc hst hm hw ?_
  intro mid n3 same hc hst hm hw above3 bound3 _
  have hs := cont mid same
  clear cont same
  show SAhead F g S C mid ek
  dsimp only [t_2ed4_c229] at hs
  step_spine_all
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  fmp_simp at hst
  have lo3 : 0x80 ≤ n3.toNat := by omega
  obtain ⟨M3, hm, e3, h3, b3⟩ : ∃ M3, nx.start.state.memory.ByteEq M3 ∧ M3.wordAt 0x40 = n3 ∧
      SafeHead (M3.byteAt n3.toNat) ∧ AllocatedMemoryKept M M3 := by
    refine ⟨_, hm, by fmp_simp, by unfold SafeHead; fmp_simp; head_simp; decide +kernel, b2.trans ?_⟩
    constructor
    · rw [e2]
      fmp_simp
      exact above3
    · intro j low high
      rw [e2] at high
      rw [Memory.wordAt_write_self, U256.add_comm (xs := Bytes.toU256 [32]),
        (fmp_add_ge lo2 bound (show (Bytes.toU256 [32]).toNat < 2 ^ 64 by decide)).2,
        (fmp_add_ge lo2 bound (show (Bytes.toU256 [64]).toNat < 2 ^ 64 by decide)).2,
        (fmp_add_ge lo3 bound3 (show (Bytes.toU256 [4]).toNat < 2 ^ 64 by decide)).2]
      simp (disch := first | omega | (rw [U256.length_toBytes]; omega)) only
        [Memory.byteAt_write_of_lt, Memory.byteAt_write_of_ge]
  clear * - rules safe k hs hc hst hm hw lo3 bound3 e3 h3 b3
  refine cpsPre_jump (show cert.prog[260]? = some t_2f0f_c260 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_2f0f_c260] at hs
  show SAhead F g S C nx ek
  step_spine_all
  apply cpsPre_gas hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show SAhead F g S C nx ek
  refine SAhead.staticcallSafe rules safe hs hc hst hm (Or.inr h3) ?_
  intro nx flag bytes hs hc hst _ hm
  have hw : nx.start.state.world = nx.start.state.world := rfl
  obtain ⟨M4, hm, e4, b4⟩ : ∃ M4, nx.start.state.memory.ByteEq M4 ∧ M4.wordAt 0x40 = n3 ∧
      AllocatedMemoryKept M M4 := by
    refine ⟨_, hm, by fmp_simp; exact e3, b3.trans ?_⟩
    constructor
    · fmp_simp
      exact Nat.le_refl _
    · intro j _ high
      rw [e3] at high
      exact Memory.byteAt_write_of_lt high
  have f4 : FmpOk M4 := by rw [FmpOk, e4]; exact ⟨lo3, bound3⟩
  clear * - k hs hc hst hm hw f4 lo3 b4 e4
  show SAhead F g S C nx ek
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    show SAhead F g S C nx ek
    exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)
  intro nx _ hs hc hst hm hw
  show SAhead F g S C nx ek
  dsimp only [t_2f44_c260] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    show SAhead F g S C nx ek
    dsimp only [t_2f5c_c260] at hs
    step_spine_all
    refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    simp only [List.set] at hst
    exact k mid _ _ same hc hst hm f4 b4
  intro nx _ hs hc hst hm hw
  show SAhead F g S C nx ek
  dsimp only [t_2f60_c260] at hs
  step_spine_all
  apply cpsPre_returndatasize hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show SAhead F g S C nx ek
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs hc hst hm hw
    show SAhead F g S C nx ek
    dsimp only [t_2f86_c260] at hs
    step_spine_all
    apply cpsPre_returndatasize hs hc hst hm hw
    intro nx _ hs hc hst hm hw
    show SAhead F g S C nx ek
    step_spine_all
    refine SAhead.enterCall (show cert.prog[143]? = some t_2f70_c143 from rfl) hs hc hst hm hw ?_
    intro nx ek' _ _ hs hc hst hm hw cont
    dsimp only [t_2f70_c143] at hs
    show SAhead F g S C nx ek'
    step_spine_all
    refine SAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
    intro nx ek'' _ _ hs hc hst hm hw cont'
    refine allocS hs hc hst hm hw ?_
    intro mid n5 same hc hst hm hw above5 bound5 _
    have hs := cont' mid same
    clear cont' same
    show SAhead F g S C mid ek'
    dsimp only [t_2f7a_c143] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[142]? = some t_2f8d_c142 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    refine decodeWordS hs hc hst hm hw ?_
    intro mid v same hc hst hm hw
    have hs := cont mid same
    clear cont same
    show SAhead F g S C mid ek
    dsimp only [t_2f82_c260] at hs
    step_spine_all
    refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    simp only [List.set] at hst
    exact k mid _ _ same hc hst hm (FmpOk.set (by omega) bound5)
      (b4.trans (AllocatedMemoryKept.allocate (e4.symm ▸ above5)))
  · intro nx _ hs hc hst hm hw
    show SAhead F g S C nx ek
    dsimp only [t_2f70_c260] at hs
    step_spine_all
    refine SAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
    intro nx ek' _ _ hs hc hst hm hw cont
    refine allocS hs hc hst hm hw ?_
    intro mid n5 same hc hst hm hw above5 bound5 _
    have hs := cont mid same
    clear cont same
    show SAhead F g S C mid ek
    dsimp only [t_2f7a_c260] at hs
    step_spine_all
    refine SAhead.enterCall (show cert.prog[142]? = some t_2f8d_c142 from rfl) hs hc hst hm hw ?_
    intro nx ek' _ _ hs hc hst hm hw cont
    refine decodeWordS hs hc hst hm hw ?_
    intro mid v same hc hst hm hw
    have hs := cont mid same
    clear cont same
    show SAhead F g S C mid ek
    dsimp only [t_2f82_c260] at hs
    step_spine_all
    refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    simp only [List.set] at hst
    exact k mid _ _ same hc hst hm (FmpOk.set (by omega) bound5)
      (b4.trans (AllocatedMemoryKept.allocate (e4.symm ▸ above5)))

end Blanc.Lift.UniswapV4.PositionManager.HandlerFmp

import Blanc.Lift.UniswapV4.PositionManager.ShellLoop
import Blanc.Lift.UniswapV4.PositionManager.ActionKit
import Blanc.Lift.UniswapV4.PositionManager.PermitKit

/-!
# The `modifyLiquidities` frame's one call sends `unlock` the request's `bytes`

Goal `blanc-uniswap-line-v1`, row B2f. A frame of the deployed position manager entered with the
selector of `modifyLiquidities` (`0xdd46508f`) is walked from its first instruction over a prefix
run (any exit), in `Ahead F S (UnlockSends F)`, with memory tracked (`fromStart`'s `FmpOk`):

* the arm (`0x20c5`) checks the call data's length and the `bytes` offset, and the decoder `157`
  (walked, not crossed) checks the `bytes` length below `2^64` (`lenBound`), else reverts;
* the deadline and `isNotLocked` checks, the `TSTORE` of `CALLER`;
* at `0x214e` the selector word `0x48c89491…` is stored at the free-memory pointer `P`, the
  offset word at `P + 4`; the encoder `166` (walked) writes the length at `P + 0x24`, the bytes at
  `P + 0x44` and a zero word after them, all above `P` (no wrap: `P` and the length are below
  `2^64`);
* the `CALL` at `0x21ba` reads its input from `P` over the rounded length and the `0x44` header
  bytes (`size_eq`), so its data is `unlockWindow` of the frame's call data (`read_window`):
  `unlock`'s selector, the offset `0x20`, the `bytes` length word, the bytes, and zero padding.

Every spawn of the frame meets `UnlockSends` (`modifyFrameSends`), hence `UnlockHead` (the call
data's first byte is `0x48`, `modifyFrame`), and no node after it spawns (`TailNoSpawn`,
`modifyFrameOnce`: the frame makes one call); the code after
the call and every revert are crossed by their decided absence of a store or a message
(`modQuiet`, `modClosed`). `S` is arbitrary: the walk meets no store.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerEntry ActionKit ShellLoop

/-- The helpers the arm reaches, but for the arm itself: no store, no message. -/
def modQuiet : List Bool :=
  (List.range cert.prog.length).map [6, 25, 116, 118, 135, 157, 166, 191, 192, 199, 241].contains

theorem modQuiet_checked : entriesAheadQuiet cert.prog modQuiet = true := by decide +kernel

/-- The reverting helpers. -/
def modClosed : List Bool := (List.range cert.prog.length).map [6, 116].contains

theorem modClosed_checked : entriesAheadClosed cert.prog modQuiet modClosed = true := by
  decide +kernel

theorem prog157 : cert.prog[157]? = some t_02b7_c157 := rfl
theorem prog166 : cert.prog[166]? = some t_23c0_c166 := rfl



section

variable {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [walk : SpineStep R] [cutR : SpineCut R]
  {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
  {ctx : CallContext} {mem : Memory} {W : World}

theorem cpsPre_timestamp {st : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .timestamp) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.block.timestamp :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) : R nd endN :=
  cpsPre_contextWord (by decide) (word := fun cx => cx.block.timestamp) PermitWalk.step_timestamp hs hctx hst
    hmem hw k

end

/-- What the walk asks of a spawn: its data begins with `unlock`'s first byte. -/
def UnlockHead (_ : Frame.Run.Node) (s : Spawn) : Prop :=
  s.child.message.context.calldata.headD 0 = 0x48

/-- Clearing a number's low five bits, below `2^256`. -/
theorem and_mask32 (x : Nat) (hx : x < 2 ^ 256) : x &&& (2 ^ 256 - 32) = 32 * (x / 32) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show 32 * (x / 32) = 2 ^ 5 * (x >>> 5) by rw [Nat.shiftRight_eq_div_pow]; rfl,
    Nat.testBit_two_pow_mul, Nat.testBit_shiftRight,
    show (2 : Nat) ^ 256 - 32 = 2 ^ 5 * (2 ^ 251 - 1) by rfl, Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_sub_one]
  by_cases h5 : 5 ≤ i
  · rw [show 5 + (i - 5) = i by omega]
    by_cases h256 : i < 256
    · simp only [h5, show i - 5 < 251 by omega, decide_true, Bool.and_true, Bool.true_and]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp only [Bool.false_and, Bool.and_false]
  · simp only [ge_iff_le, h5, decide_false, Bool.false_and, Bool.and_false]

/-- The encoded call data's length: the rounded `bytes` length and its `0x44` header bytes. -/
theorem size_eq {P L : U256} (hi : P.toNat < 2 ^ 64) (lb : L.toNat < 2 ^ 64) :
    ((L + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      224]) + (P + Bytes.toU256 [36]) + Bytes.toU256 [32] - P).toNat = 32 * ((L.toNat + 31) / 32) + 68 := by
  have h31 : (L + Bytes.toU256 [31]).toNat = L.toNat + 31 := by
    rw [toNat_add_small (by rw [show (Bytes.toU256 [31]).toNat = 31 by decide]; omega)]
    rfl
  have hR : ((L + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 224])).toNat = 32 * ((L.toNat + 31) / 32) := by
    rw [U256.toNat_and, h31]
    exact and_mask32 _ (by omega)
  have h36 : (P + Bytes.toU256 [36]).toNat = P.toNat + 36 := by
    rw [toNat_add_small (by rw [show (Bytes.toU256 [36]).toNat = 36 by decide]; omega)]
    rfl
  have hsum1 := toNat_add_small (x := (L + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 224])) (y := P + Bytes.toU256 [36]) (by omega)
  have hsum2 := toNat_add_small (x := (L + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 224]) + (P + Bytes.toU256 [36])) (y := Bytes.toU256 [32])
    (by rw [hsum1, show (Bytes.toU256 [32]).toNat = 32 by decide]; omega)
  rw [U256.toNat_sub, Nat.lowBits_eq, hsum2, hsum1, h36, show (Bytes.toU256 [32]).toNat = 32 by decide]
  omega

/-- A read at a write's start, no longer than the write, returns the written prefix. -/
theorem _root_.Blanc.Lift.Memory.read_write_take (m : Memory) (i n : Nat) (bs : Bytes) (hn : n ≤ bs.length) :
    ((m.write i bs).read i n).1 = bs.take n := by
  rw [Memory.read_eq_map]
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n
  · have hkb : k < bs.length := by omega
    rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, List.getElem?_take_of_lt hk,
      List.getElem?_eq_getElem hkb]
    rw [Memory.byteAt_write_in (Nat.le_add_right i k) (by omega), Nat.add_sub_cancel_left]
    simp only [List.getD, List.getElem?_eq_getElem hkb, Option.getD_some]
  · rw [List.getElem?_map, List.getElem?_eq_none (by rw [List.length_range]; omega),
      Option.map_none, List.getElem?_eq_none (by rw [List.length_take]; omega)]

/-- **The `unlock` window**: the selector word at `P`, the offset word at `P + 4`, the length word at
`P + 0x24`, the bytes at `P + 0x44` and a word after them, read from `P` over the rounded length
and the `0x44` header bytes. -/
theorem read_window {M : Memory} {P L R : Nat} {v w x xs z : Bytes} (hv : 4 ≤ v.length)
    (hw : w.length = 32) (hx : x.length = 32) (hxs : xs.length = L) (hz : z.length = 32)
    (hR1 : L ≤ R) (hR2 : R ≤ L + 32) :
    ((((((M.write P v).write (P + 4) w).write (P + 36) x).write (P + 68) xs).write (P + 68 + L) z).read
      P (R + 68)).1 = v.take 4 ++ w ++ x ++ xs ++ z.take (R - L) := by
  rw [show R + 68 = 4 + 32 + 32 + L + (R - L) by omega, Memory.read_append, Memory.read_append,
    Memory.read_append, Memory.read_append, show P + (4 + 32 + 32 + L) = P + 68 + L by omega,
    show P + (4 + 32 + 32) = P + 68 by omega, show P + (4 + 32) = P + 36 by omega,
    Memory.read_write_take _ _ _ _ (by omega)]
  have far {m : Memory} {i lo n : Nat} {bs : Bytes} (h : lo + n ≤ i) :
      ((m.write i bs).read lo n).1 = (m.read lo n).1 :=
    Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (Or.inr h))
  have p1 := far (m := (((M.write P v).write (P + 4) w).write (P + 36) x).write (P + 68) xs)
    (bs := z) (i := P + 68 + L) (lo := P) (n := 4) (by omega)
  have p2 := far (m := ((M.write P v).write (P + 4) w).write (P + 36) x) (bs := xs) (i := P + 68)
    (lo := P) (n := 4) (by omega)
  have p3 := far (m := (M.write P v).write (P + 4) w) (bs := x) (i := P + 36) (lo := P) (n := 4) (by omega)
  have p4 := far (m := M.write P v) (bs := w) (i := P + 4) (lo := P) (n := 4) (by omega)
  have q1 := far (m := (((M.write P v).write (P + 4) w).write (P + 36) x).write (P + 68) xs)
    (bs := z) (i := P + 68 + L) (lo := P + 4) (n := 32) (by omega)
  have q2 := far (m := ((M.write P v).write (P + 4) w).write (P + 36) x) (bs := xs) (i := P + 68)
    (lo := P + 4) (n := 32) (by omega)
  have q3 := far (m := (M.write P v).write (P + 4) w) (bs := x) (i := P + 36) (lo := P + 4) (n := 32)
    (by omega)
  have r1 := far (m := (((M.write P v).write (P + 4) w).write (P + 36) x).write (P + 68) xs)
    (bs := z) (i := P + 68 + L) (lo := P + 36) (n := 32) (by omega)
  have r2 := far (m := ((M.write P v).write (P + 4) w).write (P + 36) x) (bs := xs) (i := P + 68)
    (lo := P + 36) (n := 32) (by omega)
  have s1 := far (m := (((M.write P v).write (P + 4) w).write (P + 36) x).write (P + 68) xs)
    (bs := z) (i := P + 68 + L) (lo := P + 68) (n := L) (by omega)
  have exact {m : Memory} {i n : Nat} {bs : Bytes} (h : bs.length = n) : ((m.write i bs).read i n).1 = bs :=
    h ▸ Memory.read_write_exact m i bs
  rw [p1, p2, p3, p4, Memory.read_write_take _ _ _ _ hv, q1, q2, q3, exact hw, r1, r2, exact hx, s1,
    exact hxs]

/-- **The data `modifyLiquidities` sends `unlock`**, read from its own call data `cd`: `unlock`'s
selector, the offset `0x20`, then the `bytes` argument's length word `L` (read at the offset the
call data names), its `L` bytes, and zeros to the next multiple of 32. -/
def unlockWindow (cd : Bytes) : Bytes :=
  let off := Bytes.toU256 (cd.sliceD (Bytes.toU256 [4]).toNat 32 0)
  let L := Bytes.toU256 (cd.sliceD (Bytes.toU256 [4] + off).toNat 32 0)
  [0x48, 0xc8, 0x94, 0x91] ++ (Bytes.toU256 [32]).toBytes ++ L.toBytes ++
    cd.sliceD (Bytes.toU256 [4] + off + Bytes.toU256 [32]).toNat L.toNat 0 ++
    List.replicate ((32 - L.toNat % 32) % 32) 0

/-- What the walk asks of a spawn: its data is `unlockWindow` of the frame's call data. -/
def UnlockSends (F : Frame.Run.Node) (_ : Frame.Run.Node) (s : Spawn) : Prop :=
  s.child.message.context.calldata = unlockWindow F.start.context.calldata

/-- A spawn that sends `unlockWindow` sends data beginning with `0x48`. -/
theorem unlockHead_of_sends {F x : Frame.Run.Node} {s : Spawn} (h : UnlockSends F x s) :
    UnlockHead x s := by
  unfold UnlockHead
  rw [h]
  rfl

/-- `Ahead` with a weaker spawn condition. -/
theorem ahead_spawn_mono {F : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C C' : Frame.Run.Node → Spawn → Prop} {nd : Frame.Run.Node} {e : Option Frame.Run.Node}
    (h : ∀ x s, C x s → C' x s) (a : Ahead F S C nd e) : Ahead F S C' nd e :=
  fun loc x hx => ⟨(a loc x hx).1, fun s sp => h x s ((a loc x hx).2 s sp)⟩

/-- **No spawn after the node**: every node after it on its spine spawns nothing. -/
def TailNoSpawn (x : Frame.Run.Node) : Prop :=
  ∀ nx, x.parentNext = some nx → ∀ y ∈ Frame.Run.spine nx.run, nodeSpawn y = none

/-- After a `CALL` whose continuation is quiet, no node spawns. -/
theorem tailNoSpawn_of_call {nd : Frame.Run.Node} {f : SFunc}
    (hs : SFunc.RunPrefix cert nd (.next (.message .call) f) none) (hf : f.aheadQuiet modQuiet = true) :
    TailNoSpawn nd := by
  intro nx hnx y hy
  cases hs with
  | cut _ hpn => rw [hpn] at hnx; cases hnx
  | next _ _ hpn _ rest =>
    rw [hpn] at hnx
    cases hnx
    cases sp : nodeSpawn y with
    | none => rfl
    | some s =>
      exact (((rest.ahead_of_quiet (F := nx) (S := fun _ => True) (C := fun _ _ => False)
        modQuiet_checked hf (fun _ h => by cases h)) List.suffix_rfl y hy).2 s sp).elim

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop}

set_option hygiene false in
macro "mod_walk" : tactic => `(tactic|
  (repeat (first
    | step_spine_input
    | (simp only [List.set] at hst)
    | (refine cpsPre_timestamp hs hc hst hm hw ?_; intro nx hs hc hst hm hw)
    | (refine cpsPre_gas hs hc hst hm hw ?_; intro nx _ hs hc hst hm hw)
    | (refine cpsPre_calldatacopy hs hc hst hm hw ?_; intro nx hs hc hst hm hw))))

set_option hygiene false in
macro "mod_close" : tactic => `(tactic|
  (intro nx _ hs _ _ _ _; exact hs.ahead_of_closed modQuiet_checked modClosed_checked (by decide +kernel)))

theorem modifyArm {C : Frame.Run.Node → Spawn → Prop}
    (atCall : ∀ x s, TailNoSpawn x → UnlockSends F x s → C x s)
    (rules : F.start.context.block.rules.stateGas = none) {nd : Frame.Run.Node}
    {M : Memory} {W : World} {st : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_01dc_c367 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : Ahead F S C nd none := by
  dsimp only [t_01dc_c367] at hs
  step_spine_all
  refine cpsPre_jump (R := Ahead F S C) (show cert.prog[108]? = some t_20c5_c108 from rfl)
    hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_20c5_c108] at hs
  mod_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by mod_close)
  intro nx _ hs hc hst hm hw
  dsimp only [t_20d2_c108] at hs
  mod_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by mod_close)
  intro nx _ hs hc hst hm hw
  dsimp only [t_20e4_c108] at hs
  mod_walk
  refine Ahead.enterCall prog157 hs hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  clear * - atCall rules fmp hs hc hst hm hw cont
  generalize hoff : Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [4]).toNat 32 0) = off
    at hst
  dsimp only [t_02b7_c157] at hs
  mod_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by mod_close)
  intro nx _ hs hc hst hm hw
  clear * - atCall rules fmp hs hc hst hm hw cont hoff
  dsimp only [t_02c4_c157] at hs
  mod_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by mod_close)
  intro nx short hs hc hst hm hw
  have lenBound := PoolManager.toNat_lt_64_of_gtCheck_max64_eq_zero short
  clear * - atCall rules fmp hs hc hst hm hw cont lenBound hoff
  dsimp only [t_02d6_c157] at hs
  show Ahead F S C nx ek
  mod_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by mod_close)
  intro nx _ hs hc hst hm hw
  clear * - atCall rules fmp hs hc hst hm hw cont lenBound hoff
  dsimp only [t_02e4_c157] at hs
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show Ahead F S C mid none
  clear * - atCall rules fmp hs hc hst hm hw lenBound hoff
  generalize hLd : Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [4] + off).toNat 32 0) = L
    at hst lenBound
  generalize hq : Bytes.toU256 [4] + off + Bytes.toU256 [32] = q at hst
  dsimp only [t_20f1_c108] at hs
  mod_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by mod_close)
  intro nx _ hs hc hst hm hw
  show Ahead F S C nx none
  clear * - atCall rules fmp hs hc hst hm hw lenBound hoff hLd hq
  dsimp only [t_2124_c108] at hs
  mod_walk
  refine cpsPre_tstore (R := Ahead F S C) hs hc hst hm ?_
  intro nx hs hc hst hm _
  have hw : nx.start.state.world = nx.start.state.world := rfl
  mod_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by mod_close)
  intro nx _ hs hc hst hm hw
  show Ahead F S C nx none
  clear * - atCall rules fmp hs hc hst hm hw lenBound hoff hLd hq
  dsimp only [t_214e_c108] at hs
  mod_walk
  have fmpLo := fmp.1
  have fmpHi := fmp.2
  rw [show (Bytes.toU256 [64]).toNat = 0x40 by decide] at hst hm
  generalize M.wordAt 0x40 = P at hst hm fmpLo fmpHi
  clear * - atCall rules hs hc hst hm hw lenBound fmpLo fmpHi hoff hLd hq
  refine Ahead.enterCall prog166 hs hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  dsimp only [t_23c0_c166] at hs
  mod_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show Ahead F S C mid none
  clear * - atCall rules hs hc hst hm hw lenBound fmpLo fmpHi hoff hLd hq
  dsimp only [t_218b_c108] at hs
  mod_walk
  have h4 : (P + Bytes.toU256 [4]).toNat = P.toNat + 4 := by
    rw [toNat_add_small (by rw [show (Bytes.toU256 [4]).toNat = 4 by decide]; omega)]; rfl
  have h36 : (P + Bytes.toU256 [36]).toNat = P.toNat + 36 := by
    rw [toNat_add_small (by rw [show (Bytes.toU256 [36]).toNat = 36 by decide]; omega)]; rfl
  have h68 : (P + Bytes.toU256 [36] + Bytes.toU256 [32]).toNat = P.toNat + 68 := by
    rw [toNat_add_small (by rw [h36, show (Bytes.toU256 [32]).toNat = 32 by decide]; omega), h36]; rfl
  have hL : (P + Bytes.toU256 [36] + L).toNat = P.toNat + 36 + L.toNat := by
    rw [toNat_add_small (by rw [h36]; omega), h36]
  have hd : (P + Bytes.toU256 [36] + L + Bytes.toU256 [32]).toNat = P.toNat + 36 + L.toNat + 32 := by
    rw [toNat_add_small (by rw [hL, show (Bytes.toU256 [32]).toNat = 32 by decide]; omega), hL]; rfl
  refine Ahead.call (hc ▸ rules) hs rfl hst hm ?_ ?_
  · intro s _ data
    apply atCall _ s (tailNoSpawn_of_call hs (by decide +kernel))
    clear * - data fmpHi lenBound hoff hLd hq h4 h36 h68 hd
    unfold UnlockSends unlockWindow
    rw [data, hd, h68, h36, h4, size_eq fmpHi lenBound,
      show P.toNat + 36 + L.toNat + 32 = P.toNat + 68 + L.toNat by omega,
      read_window (by decide) (U256.length_toBytes _) (U256.length_toBytes _) (by unfold List.sliceD; exact List.takeD_length _ _ _)
        (U256.length_toBytes _) (by omega) (by omega)]
    dsimp only
    rw [hoff, hLd, hq, show (Bytes.toU256 []).toBytes = List.replicate 32 0 by decide, List.take_replicate,
      show min (32 * ((L.toNat + 31) / 32) - L.toNat) 32 = (32 - L.toNat % 32) % 32 by omega]
    rfl
  · intro nx _ _ hs _ _ _ _
    exact hs.ahead_of_quiet modQuiet_checked (by decide +kernel) (fun _ h => by cases h)

/-- **`modifyLiquidities`, from the frame's first instruction, with the data it sends**: every
spawn of the frame sends `unlockWindow` of the frame's call data. -/
theorem modifyFrameSends (rules : F.start.context.block.rules.stateGas = none)
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      ShellLock.Shell.selector .modify)
    (long : 4 ≤ F.start.context.calldata.length) (sized : F.start.context.calldata.length < 2 ^ 128)
    {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : Ahead F S (UnlockSends F) nd none :=
  fromStart (idx := 367) (by decide +kernel) rfl (by decide) selector long sized hs hc hst hm hw
    fun _ _ _ fmp hs hc hst hm hw => modifyArm (fun _ _ _ h => h) rules fmp hs hc hst hm hw

/-- **`modifyLiquidities`, from the frame's first instruction**: every spawn of the frame sends
call data beginning with `unlock`'s first byte (`0x48`). -/
theorem modifyFrame (rules : F.start.context.block.rules.stateGas = none)
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      ShellLock.Shell.selector .modify)
    (long : 4 ≤ F.start.context.calldata.length) (sized : F.start.context.calldata.length < 2 ^ 128)
    {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : Ahead F S UnlockHead nd none :=
  ahead_spawn_mono (fun _ _ h => unlockHead_of_sends h)
    (modifyFrameSends rules selector long sized hs hc hst hm hw)


/-- **`modifyLiquidities`, from the frame's first instruction, makes its one call last**: every
spawn of the frame sends `unlockWindow` of the frame's call data, and no node after it spawns. -/
theorem modifyFrameOnce (rules : F.start.context.block.rules.stateGas = none)
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      ShellLock.Shell.selector .modify)
    (long : 4 ≤ F.start.context.calldata.length) (sized : F.start.context.calldata.length < 2 ^ 128)
    {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) :
    Ahead F S (fun x s => UnlockSends F x s ∧ TailNoSpawn x) nd none :=
  fromStart (idx := 367) (by decide +kernel) rfl (by decide) selector long sized hs hc hst hm hw
    fun _ _ _ fmp hs hc hst hm hw => modifyArm (fun _ _ t h => ⟨h, t⟩) rules fmp hs hc hst hm hw

end

end Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead

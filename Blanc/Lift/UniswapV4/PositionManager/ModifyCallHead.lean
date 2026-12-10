import Blanc.Lift.UniswapV4.PositionManager.ShellLoop
import Blanc.Lift.UniswapV4.PositionManager.ActionKit

/-!
# The `modifyLiquidities` frame's one call begins with `unlock`'s selector

Goal `blanc-uniswap-line-v1`, row B2f. A frame of the deployed position manager entered with the
selector of `modifyLiquidities` (`0xdd46508f`) is walked from its first instruction over a prefix
run (any exit), in `Ahead F S UnlockHead`, with memory tracked (`fromStart`'s `FmpOk`):

* the arm (`0x20c5`) checks the call data's length and the `bytes` offset, and the decoder `157`
  (walked, not crossed) checks the `bytes` length below `2^64` (`lenBound`), else reverts;
* the deadline and `isNotLocked` checks, the `TSTORE` of `CALLER`;
* at `0x214e` the selector word `0x48c89491…` is stored at the free-memory pointer `P`, the
  offset word at `P + 4`; the encoder `166` (walked) writes the length at `P + 0x24`, the bytes at
  `P + 0x44` and a zero word after them, all above `P` (no wrap: `P` and the length are below
  `2^64`);
* the `CALL` at `0x21ba` reads its input from `P`, of positive length (`size_pos`), so its data's
  first byte is `0x48` (`byteAt_word_under`).

Every spawn of the frame meets `UnlockHead` (the call data's first byte is `0x48`); the code after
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

theorem step_timestamp {ctx : CallContext} {s s' : Frame.State}
    (run : NextOp.Run ctx s (.plain .timestamp) s') :
    s'.stack = ctx.block.timestamp :: s.stack ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, args, rest, hs, hmem, hworld, hout⟩ := step_word_ok (op := .timestamp) rfl run
  dsimp only [WordRow.context, Words.toList] at hs hout
  rw [List.nil_append] at hs
  rw [← hs] at hout
  exact ⟨hout, hmem, hworld⟩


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
  cpsPre_contextWord (by decide) (word := fun cx => cx.block.timestamp) step_timestamp hs hctx hst
    hmem hw k

end

/-- What the walk asks of a spawn: its data begins with `unlock`'s first byte. -/
def UnlockHead (_ : Frame.Run.Node) (s : Spawn) : Prop :=
  s.child.message.context.calldata.headD 0 = 0x48

/-- The first byte of a word written at `P` survives four writes above `P`. -/
theorem byteAt_word_under {M : Memory} {P : Nat} {v : U256} {a b c d : Nat} {xs ys zs ws : Bytes}
    (ha : P < a) (hb : P < b) (hc : P < c) (hd : P < d) :
    ((((M.write P v.toBytes).write a xs).write b ys).write c zs |>.write d ws).byteAt P =
      v.toBytes.getD 0 0 := by
  rw [Memory.byteAt_write_of_lt hd, Memory.byteAt_write_of_lt hc, Memory.byteAt_write_of_lt hb,
    Memory.byteAt_write_of_lt ha,
    Memory.byteAt_write_in (Nat.le_refl _) (by rw [U256.length_toBytes]; omega), Nat.sub_self]

/-- The encoded call data's length: the rounded `bytes` length and its `0x44` header bytes. -/
theorem size_pos {P L : U256} (hi : P.toNat < 2 ^ 64) (lb : L.toNat < 2 ^ 64) :
    ((L + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      224]) + (P + Bytes.toU256 [36]) + Bytes.toU256 [32] - P).toNat ≠ 0 := by
  have h31 : (L + Bytes.toU256 [31]).toNat = L.toNat + 31 := by
    rw [toNat_add_small (by rw [show (Bytes.toU256 [31]).toNat = 31 by decide]; omega)]
    rfl
  have hR := Nat.and_le_left (n := (L + Bytes.toU256 [31]).toNat) (m := (Bytes.toU256 [255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 224]).toNat)
  rw [← U256.toNat_and, h31] at hR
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

theorem modifyArm (rules : F.start.context.block.rules.stateGas = none) {nd : Frame.Run.Node}
    {M : Memory} {W : World} {st : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_01dc_c367 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : Ahead F S UnlockHead nd none := by
  dsimp only [t_01dc_c367] at hs
  step_spine_all
  refine cpsPre_jump (R := Ahead F S UnlockHead) (show cert.prog[108]? = some t_20c5_c108 from rfl)
    hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_20c5_c108] at hs
  mod_walk
  refine cpsPre_branch (R := Ahead F S UnlockHead) hs hc hst hm hw ?_ (by mod_close)
  intro nx _ hs hc hst hm hw
  dsimp only [t_20d2_c108] at hs
  mod_walk
  refine cpsPre_branch (R := Ahead F S UnlockHead) hs hc hst hm hw ?_ (by mod_close)
  intro nx _ hs hc hst hm hw
  dsimp only [t_20e4_c108] at hs
  mod_walk
  refine Ahead.enterCall prog157 hs hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  clear * - rules fmp hs hc hst hm hw cont
  generalize Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [4]).toNat 32 0) = off
    at hst
  dsimp only [t_02b7_c157] at hs
  mod_walk
  refine cpsPre_branch (R := Ahead F S UnlockHead) hs hc hst hm hw ?_ (by mod_close)
  intro nx _ hs hc hst hm hw
  clear * - rules fmp hs hc hst hm hw cont
  dsimp only [t_02c4_c157] at hs
  mod_walk
  refine cpsPre_branch (R := Ahead F S UnlockHead) hs hc hst hm hw ?_ (by mod_close)
  intro nx short hs hc hst hm hw
  have lenBound := PoolManager.toNat_lt_64_of_gtCheck_max64_eq_zero short
  clear * - rules fmp hs hc hst hm hw cont lenBound
  dsimp only [t_02d6_c157] at hs
  show Ahead F S UnlockHead nx ek
  mod_walk
  refine cpsPre_branch (R := Ahead F S UnlockHead) hs hc hst hm hw ?_ (by mod_close)
  intro nx _ hs hc hst hm hw
  clear * - rules fmp hs hc hst hm hw cont lenBound
  dsimp only [t_02e4_c157] at hs
  refine cpsPre_ret (R := Ahead F S UnlockHead) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show Ahead F S UnlockHead mid none
  clear * - rules fmp hs hc hst hm hw lenBound
  generalize Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [4] + off).toNat 32 0) = L
    at hst lenBound
  generalize Bytes.toU256 [4] + off + Bytes.toU256 [32] = q at hst
  clear off
  dsimp only [t_20f1_c108] at hs
  mod_walk
  refine cpsPre_branch (R := Ahead F S UnlockHead) hs hc hst hm hw ?_ (by mod_close)
  intro nx _ hs hc hst hm hw
  show Ahead F S UnlockHead nx none
  clear * - rules fmp hs hc hst hm hw lenBound
  dsimp only [t_2124_c108] at hs
  mod_walk
  refine cpsPre_tstore (R := Ahead F S UnlockHead) hs hc hst hm ?_
  intro nx hs hc hst hm _
  have hw : nx.start.state.world = nx.start.state.world := rfl
  mod_walk
  refine cpsPre_branch (R := Ahead F S UnlockHead) hs hc hst hm hw ?_ (by mod_close)
  intro nx _ hs hc hst hm hw
  show Ahead F S UnlockHead nx none
  clear * - rules fmp hs hc hst hm hw lenBound
  dsimp only [t_214e_c108] at hs
  mod_walk
  have fmpLo := fmp.1
  have fmpHi := fmp.2
  rw [show (Bytes.toU256 [64]).toNat = 0x40 by decide] at hst hm
  generalize M.wordAt 0x40 = P at hst hm fmpLo fmpHi
  clear * - rules hs hc hst hm hw lenBound fmpLo fmpHi
  refine Ahead.enterCall prog166 hs hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  dsimp only [t_23c0_c166] at hs
  mod_walk
  refine cpsPre_ret (R := Ahead F S UnlockHead) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show Ahead F S UnlockHead mid none
  clear * - rules hs hc hst hm hw lenBound fmpLo fmpHi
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
  have size := size_pos (L := L) fmpHi lenBound
  refine Ahead.call (hc ▸ rules) hs rfl hst hm ?_ ?_
  · intro s _ data
    unfold UnlockHead
    rw [data, Memory.read_headD]
    simp only [size, ↓reduceIte]
    rw [byteAt_word_under (by omega) (by omega) (by omega)
      (by omega)]
    decide
  · intro nx _ _ hs _ _ _ _
    exact hs.ahead_of_quiet modQuiet_checked (by decide +kernel) (fun _ h => by cases h)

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
  fromStart (idx := 367) (by decide +kernel) rfl (by decide) selector long sized hs hc hst hm hw
    fun _ _ _ fmp hs hc hst hm hw => modifyArm rules fmp hs hc hst hm hw

end

end Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead

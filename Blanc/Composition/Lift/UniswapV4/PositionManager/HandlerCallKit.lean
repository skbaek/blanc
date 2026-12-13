import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerBurn
import Blanc.Composition.Lift.UniswapV4.PositionManager.TailKit
import Blanc.Uniswap.V4.LiquidityCall
import Blanc.Lift.UniswapV4.PoolManager.SwapBitmapWords

/-! Shared packet, reply and slippage proofs for the position manager's liquidity calls. -/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn TailKit

/-! ### The write chain, over memory -/

/-- A write at or above the end of a read keeps the read. -/
theorem Memory.read_write_above (M : Memory) {i n j : Nat} (bs : Bytes) (h : i + n ≤ j) :
    ((M.write j bs).read i n).1 = (M.read i n).1 :=
  Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint M j i (i + n) bs (Or.inr h))

/-- A read of at least four bytes selects with its first four. -/
theorem calldataSelector_read (M : Memory) {i n : Nat} (h : 4 ≤ n) :
    calldataSelector (M.read i n).1 = (Bytes.toU256 (M.read i 4).1).toNat := by
  unfold calldataSelector
  rw [show n = 4 + (n - 4) from by omega, Memory.read_append, List.append_assoc,
    List.take_left' (Memory.read_length _ _ _)]

/-- A word wholly inside a read is that read's call-data word. -/
theorem calldataWord_of_read (M : Memory) {i n : Nat} (k : Nat) (h : 4 + 32 * k + 32 ≤ n) :
    calldataWord (M.read i n).1 k = (M.wordAt (i + (4 + 32 * k))).toNat := by
  have split : (M.read i n).1 = (M.read i (4 + 32 * k)).1 ++
      ((M.read (i + (4 + 32 * k)) 32).1 ++ (M.read (i + (4 + 32 * k) + 32) (n - (4 + 32 * k + 32))).1) := by
    rw [← Memory.read_append, ← Memory.read_append, show 4 + 32 * k + (32 + (n - (4 + 32 * k + 32))) = n
      from by omega]
  unfold calldataWord Memory.wordAt
  rw [split, List.drop_left' (Memory.read_length _ _ _), List.append_assoc,
    List.take_left' (Memory.read_length _ _ _)]

/-- The selector bytes of `modifyLiquidity`. -/
def selBytes : Bytes := [0x5a, 0x6b, 0xcf, 0xda]

theorem selModifyLiquidity_bytes : V4.selModifyLiquidity = (Bytes.toU256 selBytes).toNat := by
  decide +kernel

/-- The selector word's first four bytes are `selBytes`. -/
theorem selWord_read (M : Memory) (i : Nat) :
    ((M.write i (Bytes.toU256 [0x5a, 0x6b, 0xcf, 0xda, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).toBytes).read i 4).1 = selBytes := by
  have h := Memory.read_write_exact M i (Bytes.toU256 [0x5a, 0x6b, 0xcf, 0xda, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).toBytes
  rw [U256.length_toBytes, show (32 : Nat) = 4 + 28 from rfl, Memory.read_append] at h
  have h4 := congrArg (List.take 4) h
  rw [List.take_left' (Memory.read_length _ _ _)] at h4
  rw [h4]
  decide +kernel

/-! ### The packet's two facts, carried through the encoder's writes -/

/-- **The packet before the salt is copied**: the selector at `q`, the salt `x` in the parameter
words at `p + 0x60`, the free pointer `q`. -/
def Packet (M : Memory) (q p x : U256) : Prop :=
  (M.read q.toNat 4).1 = selBytes ∧ M.wordAt (p.toNat + 96) = x ∧ M.wordAt 0x40 = q

/-- **The packet after the salt is copied**: the selector at `q`, the salt `x` as the call's ninth
word (at `q + 0x104`), the free pointer `q`. -/
def Packet2 (M : Memory) (q x : U256) : Prop :=
  (M.read q.toNat 4).1 = selBytes ∧ M.wordAt (q.toNat + 0x104) = x ∧ M.wordAt 0x40 = q

/-- A sum of two words below `2^128` does not wrap. -/
theorem toNat_add_lt128 {x c : U256} (hx : x.toNat < 2 ^ 128) (hc : c.toNat < 2 ^ 128) :
    (x + c).toNat = x.toNat + c.toNat :=
  toNat_add_small (by omega)

/-! Constant offsets. -/

theorem c4 : (Bytes.toU256 [4]).toNat = 4 := rfl
theorem c31 : (Bytes.toU256 [31]).toNat = 31 := rfl
theorem c32 : (Bytes.toU256 [32]).toNat = 32 := rfl
theorem c64 : (Bytes.toU256 [64]).toNat = 64 := rfl
theorem c96 : (Bytes.toU256 [96]).toNat = 96 := rfl
theorem c128 : (Bytes.toU256 [128]).toNat = 128 := rfl
theorem c160 : (Bytes.toU256 [160]).toNat = 160 := rfl
theorem c192 : (Bytes.toU256 [192]).toNat = 192 := rfl
theorem c224 : (Bytes.toU256 [224]).toNat = 224 := rfl
theorem c1_0 : (Bytes.toU256 [1, 0]).toNat = 256 := rfl
theorem c1_32 : (Bytes.toU256 [1, 32]).toNat = 288 := rfl
theorem c1_64 : (Bytes.toU256 [1, 64]).toNat = 320 := rfl

/-- Offsets of the encoder's writes, as numbers: rewrite a no-wrap sum, then the constants. -/
macro "idx_arith" : tactic =>
  `(tactic| (rw [toNat_add_lt128 (by omega) (by decide)]; simp only [c4, c31, c32, c64, c96, c128, c160, c192, c224, c1_0, c1_32, c1_64]; omega))

/-- A write at or above `q + 4` keeps `Packet`, the parameter words lying below `q`. -/
theorem Packet.write {M : Memory} {q p x : U256} {j : Nat} {bs : Bytes} (pk : Packet M q p x)
    (hq : q.toNat = p.toNat + 128) (lo : 128 ≤ p.toNat) (hj : q.toNat + 4 ≤ j) :
    Packet (M.write j bs) q p x := by
  obtain ⟨sel, salt, e40⟩ := pk
  refine ⟨?_, ?_, ?_⟩
  · rw [Memory.read_write_above _ _ hj, sel]
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), salt]
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), e40]

/-- A write at or above `q + 0x124` keeps `Packet2`. -/
theorem Packet2.write {M : Memory} {q x : U256} {j : Nat} {bs : Bytes} (pk : Packet2 M q x)
    (lo : 128 ≤ q.toNat) (hj : q.toNat + 0x124 ≤ j) : Packet2 (M.write j bs) q x := by
  obtain ⟨sel, salt, e40⟩ := pk
  refine ⟨?_, ?_, ?_⟩
  · rw [Memory.read_write_above _ _ (by omega), sel]
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), salt]
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), e40]

/-- The salt's copy to `q + 0x104` turns `Packet` into `Packet2`. -/
theorem Packet.copy {M : Memory} {q p x : U256} {j : Nat} (pk : Packet M q p x) (lo : 128 ≤ p.toNat)
    (hq : q.toNat = p.toNat + 128) (hj : j = q.toNat + 0x104) : Packet2 (M.write j x.toBytes) q x := by
  obtain ⟨sel, -, e40⟩ := pk
  subst hj
  refine ⟨?_, Memory.wordAt_write_self _ _ _, ?_⟩
  · rw [Memory.read_write_above _ _ (by omega), sel]
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), e40]

/-- **What the call reads from `Packet2`**: a read of at least `0x124` bytes at `q` selects
`modifyLiquidity` and carries `x` as its ninth word. -/
theorem Packet2.calldata {M : Memory} {q x : U256} {n : Nat} (pk : Packet2 M q x) (hn : 0x124 ≤ n) :
    calldataSelector (M.read q.toNat n).1 = V4.selModifyLiquidity ∧
      calldataWord (M.read q.toNat n).1 8 = x.toNat := by
  refine ⟨?_, ?_⟩
  · rw [calldataSelector_read _ (by omega), pk.1, selModifyLiquidity_bytes]
  · rw [calldataWord_of_read _ 8 (by omega), show q.toNat + (4 + 32 * 8) = q.toNat + 0x104 from rfl, pk.2.1]

/-! ### The checks after the call: no store, no message, memory kept -/

section

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
  {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}

/-- The `int128` range check at `0x592c`. -/
theorem range212 {a ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_592c_c212 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (v : U256), ek = some mid → mid.start.context = ctx → mid.start.state.stack = v :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → EAhead F g S C mid none) :
    EAhead F g S C nd ek := by
  dsimp only [t_592c_c212] at hs
  step_spine_all
  refine cpsPre_branch (R := EAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_5939_c212] at hs
    refine cpsPre_ret (R := EAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    exact k mid _ same hc hst hm hw
  · intro nx _ hs _ _ _ _
    exact EAhead.drop (hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel))

/-- The `uint128` range check at `0x593a`. -/
theorem range213 {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R]
    {a ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_593a_c213 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (v : U256), ek = some mid → mid.start.context = ctx → mid.start.state.stack = v :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → R mid none) :
    R nd ek := by
  dsimp only [t_593a_c213] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_5945_c213] at hs
    step_spine_all
    refine cpsPre_ret (R := R) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    exact TailWalk.irr (k mid _ same hc hst hm hw)
  · intro nx _ hs _ _ _ _
    exact TailWalk.closed hs ⟨⟨_, _, quiet_checked, closed_checked, by decide +kernel⟩, by decide +kernel⟩

/-- A balance delta's first amount: its high half, arithmetically shifted down (`sar 128`). -/
def amt0 (x : U256) : U256 := x.arithmeticShiftRight (Bytes.toU256 [128]).toNat

/-- A balance delta's second amount: its low half, sign-extended from bit 127 (`signextend 15`). -/
def amt1 (x : U256) : U256 := (Bytes.toU256 [15]).signextend x

/-- The low-128-bit mask. -/
def mask128 : U256 := Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255]

/-- Two `int128` amounts packed as a balance delta: `d0` high, `d1`'s low bits low. -/
def packDelta (d0 d1 : U256) : U256 := (d0 <<< (Bytes.toU256 [128]).toNat).or (mask128.and d1)

/-- **The `int128` range check at `0x592c`, its value kept**: it returns `a` when `a` is its own
`int128` sign extension, and reverts otherwise. -/
theorem range212R {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R]
    {a ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_592c_c212 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = a :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W →
      (Bytes.toU256 [15]).signextend a = a → R mid none) :
    R nd ek := by
  dsimp only [t_592c_c212] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx hz hs hc hst hm hw
    dsimp only [t_5939_c212] at hs
    refine cpsPre_ret (R := R) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    have hx := Blanc.Lift.WordBits.U256.sub_eq_zero_iff'.mp hz
    simp only [List.set] at hst
    rw [hx] at hst
    exact TailWalk.irr (k mid same hc hst hm hw hx)
  · intro nx _ hs _ _ _ _
    exact TailWalk.closed hs ⟨⟨_, _, quiet_checked, closed_checked, by decide +kernel⟩, by decide +kernel⟩

/-- **The `uint128` range check at `0x593a`, its value kept**: it reverts when the `int128` sign
extension of `a` is negative, and returns `a`'s low 128 bits otherwise. -/
theorem range213R {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R]
    {a ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_593a_c213 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = U256.and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255]) a :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W →
      (U256.signextend (Bytes.toU256 [15]) a).sltCheck (Bytes.toU256 []) = 0 → R mid none) :
    R nd ek := by
  dsimp only [t_593a_c213] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx hz hs hc hst hm hw
    dsimp only [t_5945_c213] at hs
    step_spine_all
    refine cpsPre_ret (R := R) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    exact TailWalk.irr (k mid same hc hst hm hw hz)
  · intro nx _ hs _ _ _ _
    exact TailWalk.closed hs ⟨⟨_, _, quiet_checked, closed_checked, by decide +kernel⟩, by decide +kernel⟩

/-- The delta's difference at `0x50b0`. -/
theorem delta145 {a b ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_50b0_c145 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: b :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (v : U256), ek = some mid → mid.start.context = ctx → mid.start.state.stack = v :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → EAhead F g S C mid none) :
    EAhead F g S C nd ek := by
  dsimp only [t_50b0_c145] at hs
  step_spine_all
  refine EAhead.enterCall (show cert.prog[212]? = some t_592c_c212 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine range212 hs hc hst hm hw ?_
  intro mid v same hc hst hm hw
  have hs := cont mid same
  show EAhead F g S C mid ek
  dsimp only [t_50c5_c145] at hs
  step_spine_all
  refine EAhead.enterCall (show cert.prog[212]? = some t_592c_c212 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine range212 hs hc hst hm hw ?_
  intro mid v same hc hst hm hw
  have hs := cont mid same
  show EAhead F g S C mid ek
  dsimp only [t_50d3_c145] at hs
  step_spine_all
  refine cpsPre_ret (R := EAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  exact k mid _ same hc hst hm hw

/-- **The delta's difference at `0x50b0`, its value kept**: from `[a, b]` it takes the high
(`sar 128`) and the low (`signextend 15`) `int128` halves, subtracts `b`'s from `a`'s in each, reverts
unless both differences fit `int128`, and returns them packed. -/
theorem delta145R {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R]
    {a b ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_50b0_c145 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: b :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = packDelta (amt0 a - amt0 b) (amt1 a - amt1 b) :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W →
      amt1 (amt0 a - amt0 b) = amt0 a - amt0 b → amt1 (amt1 a - amt1 b) = amt1 a - amt1 b →
      R mid none) :
    R nd ek := by
  dsimp only [t_50b0_c145] at hs
  step_spine_all
  refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h) (show cert.prog[212]? = some t_592c_c212 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine range212R hs hc hst hm hw ?_
  intro mid same hc hst hm hw x0
  have hs := cont mid same
  refine TailWalk.irr (e := ek) ?_
  dsimp only [t_50c5_c145] at hs
  step_spine_all
  refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h) (show cert.prog[212]? = some t_592c_c212 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine range212R hs hc hst hm hw ?_
  intro mid same hc hst hm hw x1
  have hs := cont mid same
  refine TailWalk.irr (e := ek) ?_
  dsimp only [t_50d3_c145] at hs
  step_spine_all
  refine cpsPre_ret (R := R) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  simp only [List.set] at hst
  exact TailWalk.irr (k mid same hc hst hm hw x0 x1)

/-- A call of the `uint128` check whose continuation reverts. -/
theorem range213_revert {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R]
    {d a ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd (.callNext 213 t_5169_c146) ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: a :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : R nd ek := by
  refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h) (show cert.prog[213]? = some t_593a_c213 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine range213 hs hc hst hm hw ?_
  intro mid v same hc hst hm hw
  have hs := cont mid same
  refine TailWalk.irr (e := ek) ?_
  exact TailWalk.closed hs ⟨⟨_, _, quiet_checked, closed_checked, by decide +kernel⟩, by decide +kernel⟩

/-- The minima check at `0x50ed`. -/
theorem minima146 {a b c ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_50ed_c146 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: b :: c :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → EAhead F g S C mid none) :
    EAhead F g S C nd ek := by
  dsimp only [t_50ed_c146] at hs
  step_spine_all
  refine EAhead.enterCall (show cert.prog[213]? = some t_593a_c213 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine range213 hs hc hst hm hw ?_
  intro mid v same hc hst hm hw
  have hs := cont mid same
  show EAhead F g S C mid ek
  dsimp only [t_5111_c146] at hs
  step_spine_all
  refine cpsPre_branch (R := EAhead F g S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs hc hst hm hw
    dsimp only [t_5199_c146] at hs
    step_spine_all
    exact range213_revert hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  dsimp only [t_511d_c146] at hs
  step_spine_all
  refine EAhead.enterCall (show cert.prog[213]? = some t_593a_c213 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine range213 hs hc hst hm hw ?_
  intro mid v same hc hst hm hw
  have hs := cont mid same
  show EAhead F g S C mid ek
  dsimp only [t_513f_c146] at hs
  step_spine_all
  refine cpsPre_branch (R := EAhead F g S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs hc hst hm hw
    dsimp only [t_514e_c146] at hs
    step_spine_all
    exact range213_revert hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  dsimp only [t_514b_c146] at hs
  step_spine_all
  refine cpsPre_ret (R := EAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  exact k mid same hc hst hm hw

/-- **The minima check at `0x50ed`, its comparisons kept**: on the delta `a` and the minima `b`, `c`,
it returns only when each amount's `int128` value is non-negative and its low 128 bits are at least
the minimum's (unsigned); otherwise it reverts. -/
theorem minima146R {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R]
    {a b c ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_50ed_c146 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: b :: c :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W →
      (amt1 (amt0 a)).sltCheck (Bytes.toU256 []) = 0 →
      ((mask128.and (amt0 a)).and mask128).ltCheck (b.and mask128) = 0 →
      (amt1 (amt1 a)).sltCheck (Bytes.toU256 []) = 0 →
      ((mask128.and (amt1 a)).and mask128).ltCheck (c.and mask128) = 0 → R mid none) :
    R nd ek := by
  dsimp only [t_50ed_c146] at hs
  step_spine_all
  refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h) (show cert.prog[213]? = some t_593a_c213 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine range213R hs hc hst hm hw ?_
  intro mid same hc hst hm hw r0
  have hs := cont mid same
  refine TailWalk.irr (e := ek) ?_
  dsimp only [t_5111_c146] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs hc hst hm hw
    dsimp only [t_5199_c146] at hs
    step_spine_all
    exact range213_revert hs hc hst hm hw
  intro nx m0 hs hc hst hm hw
  dsimp only [t_511d_c146] at hs
  step_spine_all
  refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h) (show cert.prog[213]? = some t_593a_c213 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine range213R hs hc hst hm hw ?_
  intro mid same hc hst hm hw r1
  have hs := cont mid same
  refine TailWalk.irr (e := ek) ?_
  dsimp only [t_513f_c146] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs hc hst hm hw
    dsimp only [t_514e_c146] at hs
    step_spine_all
    exact range213_revert hs hc hst hm hw
  intro nx m1 hs hc hst hm hw
  dsimp only [t_514b_c146] at hs
  step_spine_all
  refine cpsPre_ret (R := R) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  exact TailWalk.irr (k mid same hc hst hm hw r0 m0 r1 m1)

/-- The allocator at `0x06ae`, with calls allowed since the check's node. -/
theorem allocE {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R]
    {x y ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_06ae_c118 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (n : U256), ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq (M.write 0x40 n.toBytes) → mid.start.state.world = W →
      x.toNat ≤ n.toNat → n.toNat < 2 ^ 64 → R mid none) : R nd ek := by
  dsimp only [t_06ae_c118] at hs
  step_spine_all
  simp only [List.set] at hst
  refine cpsPre_branchTo (R := R) hs hc hst hm hw ?_ ?_
  · intro nx fits hs hc hst hm hw
    clear * - k fits hs hc hst hm hw
    obtain ⟨high, wraps⟩ := PoolManager.u256_or_eq_zero_iff.mp fits
    have bound := PoolManager.toNat_lt_64_of_gtCheck_max64_eq_zero high
    have above := PoolManager.toNat_le_of_ltCheck_eq_zero wraps
    dsimp only [t_06eb_c118] at hs
    show R nx ek
    step_spine_all
    refine cpsPre_ret (R := R) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    exact TailWalk.irr (k mid _ same hc hst hm hw above bound)
  · intro nx g _ found hs _ _ _ _
    cases Option.some.inj (found.symm.trans (show cert.prog[6]? = some t_06a9_c6 from rfl))
    exact TailWalk.closed hs ⟨⟨_, _, quiet_checked, closed_checked, by decide +kernel⟩, by decide +kernel⟩

/-- **The two-word decoder `311`, its words read**: from `[a, b]` (the data's start and end) it
reverts unless `b - a` is at least `64` (signed), and returns the words at `a + 32` and at `a`. -/
theorem decode311R {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R]
    {a b ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_43e3_c311 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: b :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = M.wordAt (a + Bytes.toU256 [32]).toNat :: M.wordAt a.toNat :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W →
      (b - a).sltCheck (Bytes.toU256 [64]) = 0 → R mid none) : R nd ek := by
  dsimp only [t_43e3_c311] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx hz hs hc hst hm hw
    dsimp only [t_43f0_c311] at hs
    show R nx ek
    step_spine_all
    refine cpsPre_ret (R := R) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    exact TailWalk.irr (k mid same hc hst hm hw hz)
  · intro nx _ hs _ _ _ _
    exact TailWalk.closed hs ⟨⟨_, _, quiet_checked, closed_checked, by decide +kernel⟩, by decide +kernel⟩

/-- The two-word reply decoder at `0x43e3`: it reads two words of memory or reverts. -/
theorem decode311 {a b ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_43e3_c311 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: b :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (v1 v2 : U256), ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = v1 :: v2 :: rest → mid.start.state.memory.ByteEq M →
      mid.start.state.world = W → EAhead F g S C mid none) : EAhead F g S C nd ek :=
  decode311R hs hc hst hm hw fun mid same hc hst hm hw _ => k mid _ _ same hc hst hm hw

/-- **From `0x434c` to `0x4267`**: the deltas' checks, then the jump on. -/
theorem tail434c {a b c x1 x2 o info liq x0 ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_434c_c46 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: b :: x1 :: x2 :: o :: info :: liq :: c :: x0 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx (a0 a1 a2 a3 a4 a5 a6 b : U256), SFunc.RunPrefix cert nx t_4267_c44 ek →
      nx.start.context = ctx →
      nx.start.state.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: o :: info :: liq :: b :: x0 ::
        ret :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → EAhead F g S C nx ek) :
    EAhead F g S C nd ek := by
  dsimp only [t_434c_c46] at hs
  step_spine_all
  simp only [List.set] at hst
  refine EAhead.enterCall (show cert.prog[145]? = some t_50b0_c145 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine delta145 hs hc hst hm hw ?_
  intro mid v same hc hst hm hw
  have hs := cont mid same
  show EAhead F g S C mid ek
  dsimp only [t_435d_c46] at hs
  step_spine_all
  refine EAhead.enterCall (show cert.prog[146]? = some t_50ed_c146 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine minima146 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show EAhead F g S C mid ek
  dsimp only [t_4362_c46] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[44]? = some t_4267_c44 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  exact k nx _ _ _ _ _ _ _ _ hs hc hst hm hw

end

end Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall

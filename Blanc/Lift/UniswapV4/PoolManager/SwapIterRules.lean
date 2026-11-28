import Blanc.Lift.UniswapV4.PoolManager.SwapIterCallees
import Blanc.Lift.UniswapV4.PoolManager.SwapIterMem

/-!
# Slice 3 (`swap`), the iteration: entry rules of the arithmetic callees

An **entry rule** of an internal callee states what the callee does on the bytes: entered at its
tree with its argument words and the return address on top of the stack, every run that returns
leaves one word `r` related to the arguments by a `Blanc/CL` function, with memory unchanged, and
no `SSTORE` on the way (for any store predicate). `EntryRule1/2/3` are the one-, two- and three-
argument forms; `pre` restricts the arguments the caller supplies (clean widths).

The callees the iteration proves on the bytes are restated as rules here (`c124_rule`,
`c161_rule`, `c164_rule`, `c184_rule`, `c185_rule`). The others are **carried**: each `cNNNSpec`
below is a `Prop`, and the iteration lemma takes it as an explicit hypothesis.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation

/-- One-argument entry rule of the callee tree `g`. -/
def EntryRule1 (g : SFunc) (pre : U256 → Prop) (R : U256 → U256 → Prop) : Prop :=
  ∀ (nd : Frame.Run.Node) (endN : Option Frame.Run.Node) (P : Frame.Run.Node → Prop)
    (x retA : U256) (rest : List U256) (mem : Memory),
    pre x → SFunc.RunSpine cert nd g endN → nd.start.state.stack = x :: retA :: rest →
    nd.start.state.memory.ByteEq mem →
    SpineSeg P (fun mid => ∃ r, R x r ∧ mid.start.state.stack = r :: rest ∧
      mid.start.state.memory.ByteEq mem) nd endN

/-- Two-argument entry rule of the callee tree `g` (`x` on top). -/
def EntryRule2 (g : SFunc) (pre : U256 → U256 → Prop) (R : U256 → U256 → U256 → Prop) : Prop :=
  ∀ (nd : Frame.Run.Node) (endN : Option Frame.Run.Node) (P : Frame.Run.Node → Prop)
    (x y retA : U256) (rest : List U256) (mem : Memory),
    pre x y → SFunc.RunSpine cert nd g endN → nd.start.state.stack = x :: y :: retA :: rest →
    nd.start.state.memory.ByteEq mem →
    SpineSeg P (fun mid => ∃ r, R x y r ∧ mid.start.state.stack = r :: rest ∧
      mid.start.state.memory.ByteEq mem) nd endN

/-- Three-argument entry rule of the callee tree `g` (`x` on top). -/
def EntryRule3 (g : SFunc) (pre : U256 → U256 → U256 → Prop)
    (R : U256 → U256 → U256 → U256 → Prop) : Prop :=
  ∀ (nd : Frame.Run.Node) (endN : Option Frame.Run.Node) (P : Frame.Run.Node → Prop)
    (x y z retA : U256) (rest : List U256) (mem : Memory),
    pre x y z → SFunc.RunSpine cert nd g endN → nd.start.state.stack = x :: y :: z :: retA :: rest →
    nd.start.state.memory.ByteEq mem →
    SpineSeg P (fun mid => ∃ r, R x y z r ∧ mid.start.state.stack = r :: rest ∧
      mid.start.state.memory.ByteEq mem) nd endN

section Calls

variable {nd : Frame.Run.Node} {kIdx : Nat} {g f : SFunc} {endN : Option Frame.Run.Node}
  {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {d retA : U256} {rest : List U256}
  {mem : Memory} {W : Jaune.World}

theorem cpsW_call1 {pre : U256 → Prop} {R : U256 → U256 → Prop} {x : U256}
    (hrule : EntryRule1 g pre R) (hpre : pre x)
    (hmk : noWorldWriteMask.getD kIdx false = true) (hg : cert.prog[kIdx]? = some g)
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: x :: retA :: rest)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx r, R x r → SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = r :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN :=
  cpsW_call_rule (args := [x]) (R := R x) hmk hg
    (fun nx endK hs' _ hst' hm' => hrule nx endK P x retA rest mem hpre hs' hst' hm')
    hs hctx hst hmem hw k

theorem cpsW_call2 {pre : U256 → U256 → Prop} {R : U256 → U256 → U256 → Prop} {x y : U256}
    (hrule : EntryRule2 g pre R) (hpre : pre x y)
    (hmk : noWorldWriteMask.getD kIdx false = true) (hg : cert.prog[kIdx]? = some g)
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: x :: y :: retA :: rest)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx r, R x y r → SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = r :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN :=
  cpsW_call_rule (args := [x, y]) (R := R x y) hmk hg
    (fun nx endK hs' _ hst' hm' => hrule nx endK P x y retA rest mem hpre hs' hst' hm')
    hs hctx hst hmem hw k

theorem cpsW_call3 {pre : U256 → U256 → U256 → Prop} {R : U256 → U256 → U256 → U256 → Prop}
    {x y z : U256}
    (hrule : EntryRule3 g pre R) (hpre : pre x y z)
    (hmk : noWorldWriteMask.getD kIdx false = true) (hg : cert.prog[kIdx]? = some g)
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: x :: y :: z :: retA :: rest)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx r, R x y z r → SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = r :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN :=
  cpsW_call_rule (args := [x, y, z]) (R := R x y z) hmk hg
    (fun nx endK hs' _ hst' hm' => hrule nx endK P x y z retA rest mem hpre hs' hst' hm')
    hs hctx hst hmem hw k

end Calls

/-! ### The callees proved on the bytes, as rules -/

theorem c161_rule : EntryRule2 t_456e_c161 (fun _ _ => True) (fun x y r =>
    Blanc.CL.LiquidityMath.addDelta (x.toNat % 2 ^ 128) ((y.toInt).bmod (2 ^ 128)) = some r.toNat) :=
  fun _ _ _ _ _ _ _ _ _ hs hst hm => c161_spec hs rfl hst hm

theorem c124_rule : EntryRule2 t_2ffa_c124 (fun _ _ => True) (fun x y r =>
    Blanc.CL.checkedAddW x.toNat y.toNat = some r.toNat) :=
  fun _ _ _ _ _ _ _ _ _ hs hst hm => c124_spec hs rfl hst hm

theorem c173_rule : EntryRule2 t_3b29_c173 (fun _ _ => True) (fun x y r =>
    Blanc.CL.checkedI 256 (x.toInt + y.toInt) = some r.toInt) :=
  fun _ _ _ _ _ _ _ _ _ hs hst hm => c173_spec hs rfl hst hm

theorem c184_rule : EntryRule2 t_4922_c184 (fun _ _ => True) (fun x y r =>
    Blanc.CL.solDiv x.toNat y.toNat = some r.toNat) :=
  fun _ _ _ _ _ _ _ _ _ hs hst hm => c184_spec hs rfl hst hm

theorem c185_rule : EntryRule1 t_5d9b_c185 (fun _ => True) (fun x r =>
    Blanc.CL.toUint160 x.toNat = some r.toNat) :=
  fun _ _ _ _ _ _ _ _ hs hst hm => c185_spec hs rfl hst hm

theorem c164_rule : EntryRule1 t_4158_c164 (fun _ => True) (fun x r =>
    Blanc.CL.TickMath.getSqrtPriceAtTick ((x.toInt).bmod (2 ^ 24)) = some r.toNat) :=
  fun _ _ _ _ _ _ _ _ hs hst hm => c164_spec hs rfl hst hm

/-! ### The carried rules

Each is stated against `Blanc/CL` exactly, with the argument order of the bytecode (top of the
stack first) and, where the callee masks its arguments, the clean widths as the premise. -/

/-- `c158`, `TickMath.getTickAtSqrtPrice(uint160)`: the returned word is the tick as an `int24`
(the caller sign-extends it); reverts where `Blanc/CL` reverts. -/
def c158Spec : Prop :=
  EntryRule1 t_45fc_c158 (fun x => x.toNat < 2 ^ 160) fun x r =>
    Blanc.CL.TickMath.getTickAtSqrtPrice x.toNat = some ((r.toInt).bmod (2 ^ 24))

/-- `c177`, `FullMath.mulDiv(x, y, 1e6)` with the denominator constant-folded. -/
def c177Spec : Prop :=
  EntryRule2 t_5785_c177 (fun _ _ => True) fun x y r =>
    Blanc.CL.FullMath.mulDiv x.toNat y.toNat 1000000 = some r.toNat

/-- `c187`, `FullMath.mulDiv(x, Q96, y)`. -/
def c187Spec : Prop :=
  EntryRule2 t_588a_c187 (fun _ _ => True) fun x y r =>
    Blanc.CL.FullMath.mulDiv x.toNat Blanc.CL.SqrtPriceMath.q96 y.toNat = some r.toNat

/-- `c191`, `FullMath.mulDiv(x, y, z)`. -/
def c191Spec : Prop :=
  EntryRule3 t_5943_c191 (fun _ _ _ => True) fun x y z r =>
    Blanc.CL.FullMath.mulDiv x.toNat y.toNat z.toNat = some r.toNat

/-- `c182`, `FullMath.mulDivRoundingUp(x, y, z)`. -/
def c182Spec : Prop :=
  EntryRule3 t_5c68_c182 (fun _ _ _ => True) fun x y z r =>
    Blanc.CL.FullMath.mulDivRoundingUp x.toNat y.toNat z.toNat = some r.toNat

/-- Clean price and liquidity arguments: two `uint160` prices and a `uint128` liquidity. -/
def PricesClean (a b L : U256) : Prop := a.toNat < 2 ^ 160 ∧ b.toNat < 2 ^ 160 ∧ L.toNat < 2 ^ 128

/-- `c178`, `SqrtPriceMath.getAmount0Delta(a, b, L, true)`. -/
def c178Spec : Prop :=
  EntryRule3 t_5a7d_c178 PricesClean fun a b L r =>
    Blanc.CL.SqrtPriceMath.getAmount0Delta a.toNat b.toNat L.toNat true = some r.toNat

/-- `c181`, `SqrtPriceMath.getAmount0Delta(a, b, L, false)`. -/
def c181Spec : Prop :=
  EntryRule3 t_5b34_c181 PricesClean fun a b L r =>
    Blanc.CL.SqrtPriceMath.getAmount0Delta a.toNat b.toNat L.toNat false = some r.toNat

/-- `c179`, `SqrtPriceMath.getAmount1Delta(a, b, L, true)`. -/
def c179Spec : Prop :=
  EntryRule3 t_59e2_c179 PricesClean fun a b L r =>
    Blanc.CL.SqrtPriceMath.getAmount1Delta a.toNat b.toNat L.toNat true = some r.toNat

/-- `c180`, `SqrtPriceMath.getAmount1Delta(a, b, L, false)`. -/
def c180Spec : Prop :=
  EntryRule3 t_5a3d_c180 PricesClean fun a b L r =>
    Blanc.CL.SqrtPriceMath.getAmount1Delta a.toNat b.toNat L.toNat false = some r.toNat

/-- Clean price, liquidity and amount arguments of `getNextSqrtPriceFromAmount0RoundingUp`. -/
def NextClean (p L _amt : U256) : Prop := p.toNat < 2 ^ 160 ∧ L.toNat < 2 ^ 128

/-- `c183`, `SqrtPriceMath.getNextSqrtPriceFromAmount0RoundingUp(p, L, amount, true)`. -/
def c183Spec : Prop :=
  EntryRule3 t_5d07_c183 NextClean fun p L amt r =>
    Blanc.CL.SqrtPriceMath.getNextSqrtPriceFromAmount0RoundingUp p.toNat L.toNat amt.toNat true =
      some r.toNat

/-- `c192`, `SqrtPriceMath.getNextSqrtPriceFromAmount0RoundingUp(p, L, amount, false)`. -/
def c192Spec : Prop :=
  EntryRule3 t_5c91_c192 NextClean fun p L amt r =>
    Blanc.CL.SqrtPriceMath.getNextSqrtPriceFromAmount0RoundingUp p.toNat L.toNat amt.toNat false =
      some r.toNat

/-- The carried callee rules of one iteration of the swap loop, as one bundle. -/
structure IterRules : Prop where
  c158 : c158Spec
  c177 : c177Spec
  c178 : c178Spec
  c179 : c179Spec
  c180 : c180Spec
  c181 : c181Spec
  c182 : c182Spec
  c183 : c183Spec
  c187 : c187Spec
  c191 : c191Spec
  c192 : c192Spec

end Blanc.Lift.UniswapV4.PoolManager

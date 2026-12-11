import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityPrincipal
import Blanc.Lift.UniswapV4.PoolManager.SwapTickMath

/-!
# The deployed `modifyLiquidity` principal walk

From `t_1794_c20` to the delta join `t_179e_c21`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation Blanc.CL.SqrtPriceMath

theorem getSqrtPriceAtTick_lt {t : Int} {r : Nat} (h : Blanc.CL.TickMath.getSqrtPriceAtTick t = some r) :
    r < 2 ^ 160 := by
  unfold Blanc.CL.TickMath.getSqrtPriceAtTick at h
  split at h
  · rename_i hd
    obtain rfl := (Option.some.inj h).symm
    exact Blanc.CL.TickMath.sqrtPriceAtTick_lt_two_pow_160 hd.1 hd.2
  · cases h

/-- The principal walk's callees and their arithmetic, tick-math and price callees. -/
def amountsEntry (i : Nat) : Bool :=
  (63 ≤ i && i ≤ 121) || [124, 151, 154, 158, 160, 161, 164, 165, 166, 172, 173, 175, 176, 177,
    178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 201].contains i

theorem amountsClosed (i : Nat) (g : SFunc) (active : amountsEntry i = true)
    (found : cert.prog[i]? = some g) : g.internalOnly amountsEntry = true :=
  SFunc.returnTree_closed (messages := false) (by decide +kernel) i g active found

/-- The fixed stack tail of the principal walk (`0x140`, the pool id, the fee delta, the
calldata window, the two return labels, the fee delta, `0xa0`, `0x40`, the selector). -/
abbrev amountsTail (pid fees off len : U256) : List U256 :=
  [Nat.toU256 0x140, pid, fees, off, len, Bytes.toU256 [0x18, 0x4e], Bytes.toU256 [0x18, 0x60], fees,
    Nat.toU256 0xa0, Bytes.toU256 [0x40], Nat.toU256 0x5a6bcfda]

/-- Below the range (`t_18c8_c20`, current tick under the lower tick): only token 0 moves,
`getAmount0DeltaSigned` between the two tick prices, cast to `int128` and packed in the high half. -/
theorem liquidity_amounts_below {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World} {M : Memory}
    {tick sqrtP lo up d pid fees off len : U256}
    (hs : SFunc.RunSpine cert nd t_18c8_c20 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = tick :: sqrtP :: lo :: up :: d :: amountsTail pid fees off len)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx (p0 p1 a0 : U256), SFunc.RunSpine cert nx t_179e_c21 none → nx.start.context = ctx →
      nx.start.state.stack = Nat.toU256 0x5a6bcfda :: Nat.toU256 0x5a6bcfda :: Nat.toU256 0x5a6bcfda ::
        (a0 <<< (Bytes.toU256 [0x80]).toNat) :: amountsTail pid fees off len →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W →
      Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some p0.toNat →
      Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some p1.toNat →
      getAmount0DeltaSigned p0.toNat p1.toNat (d.toInt.bmod (2 ^ 128)) = some a0.toInt →
      Blanc.CL.toInt128 a0.toInt = some a0.toInt → SwapInputWalk F m G nx none) :
    SwapInputWalk F m G nd none := by
  dsimp only [t_18c8_c20] at hs
  step_spine_all
  try norm_stack hst
  refine WithQuietPrefix.readCall (g := t_4158_c164) (entry := amountsEntry) amountsClosed
    rfl (amountsClosed 164 _ (by decide) rfl) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c164_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨p0, sq0, hst, hm⟩ := data
  dsimp only [t_18dd_c20] at hs
  step_spine_all
  try norm_stack hst
  refine WithQuietPrefix.readCall (g := t_4158_c164) (entry := amountsEntry) amountsClosed
    rfl (amountsClosed 164 _ (by decide) rfl) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c164_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨p1, sq1, hst, hm⟩ := data
  dsimp only [t_18e7_c20] at hs
  step_spine_all
  try norm_stack hst
  refine WithQuietPrefix.readCall (g := t_4527_c165) (entry := amountsEntry) amountsClosed
    rfl (amountsClosed 165 _ (by decide) rfl) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run _ st mem _ => (c165_spec (P := fun _ => True) (getSqrtPriceAtTick_lt sq0)
      (getSqrtPriceAtTick_lt sq1) run st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨a0, amt0, hst, hm⟩ := data
  dsimp only [t_18ed_c20] at hs
  step_spine_all
  refine WithQuietPrefix.readCall (g := t_3785_c160) (entry := amountsEntry) amountsClosed
    rfl (amountsClosed 160 _ (by decide) rfl) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c160_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨a0', ⟨rfl, cast0⟩, hst, hm⟩ := data
  dsimp only [t_18f2_c20] at hs
  step_spine_all
  refine cpsStep_jump (f := t_179e_c21) rfl hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  rw [toInt_sx15, Int.bmod_bmod] at amt0
  exact k nx p0 p1 a0' hs hc hst hm hw sq0 sq1 amt0 cast0

/-- Above the range (`t_19a9_c20`, current tick at or over the upper tick): only token 1 moves,
`getAmount1DeltaSigned` between the two tick prices, cast to `int128` in the low half. -/
theorem liquidity_amounts_above {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World} {M : Memory}
    {sqrtP lo up d pid fees off len : U256}
    (hs : SFunc.RunSpine cert nd t_19a9_c20 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = up :: lo :: sqrtP :: d :: amountsTail pid fees off len)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx (p0 p1 a1 : U256), SFunc.RunSpine cert nx t_179e_c21 none → nx.start.context = ctx →
      nx.start.state.stack = Nat.toU256 0x5a6bcfda :: Nat.toU256 0x5a6bcfda :: Nat.toU256 0x5a6bcfda ::
        mask128W.and a1 :: amountsTail pid fees off len →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W →
      Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some p0.toNat →
      Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some p1.toNat →
      getAmount1DeltaSigned p0.toNat p1.toNat (d.toInt.bmod (2 ^ 128)) = some a1.toInt →
      Blanc.CL.toInt128 a1.toInt = some a1.toInt → SwapInputWalk F m G nx none) :
    SwapInputWalk F m G nd none := by
  dsimp only [t_19a9_c20] at hs
  step_spine_all
  try norm_stack hst
  refine WithQuietPrefix.readCall (g := t_4158_c164) (entry := amountsEntry) amountsClosed
    rfl (amountsClosed 164 _ (by decide) rfl) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c164_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨p0, sq0, hst, hm⟩ := data
  dsimp only [t_18dd_c20_1] at hs
  step_spine_all
  try norm_stack hst
  refine WithQuietPrefix.readCall (g := t_4158_c164) (entry := amountsEntry) amountsClosed
    rfl (amountsClosed 164 _ (by decide) rfl) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c164_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨p1, sq1, hst, hm⟩ := data
  dsimp only [t_19bf_c20] at hs
  step_spine_all
  try norm_stack hst
  refine WithQuietPrefix.readCall (g := t_44ca_c166) (entry := amountsEntry) amountsClosed
    rfl (amountsClosed 166 _ (by decide) rfl) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run _ st mem _ => (c166_spec (P := fun _ => True) (getSqrtPriceAtTick_lt sq0)
      (getSqrtPriceAtTick_lt sq1) run st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨a1, amt1, hst, hm⟩ := data
  dsimp only [t_18ed_c20_3] at hs
  step_spine_all
  refine WithQuietPrefix.readCall (g := t_3785_c160) (entry := amountsEntry) amountsClosed
    rfl (amountsClosed 160 _ (by decide) rfl) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c160_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨a1', ⟨rfl, cast1⟩, hst, hm⟩ := data
  dsimp only [t_19c5_c20] at hs
  step_spine_all
  refine cpsStep_jump (f := t_18f6_c23) rfl hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_18f6_c23] at hs
  step_spine_all
  refine cpsStep_jump (f := t_179e_c21) rfl hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  rw [toInt_sx15, Int.bmod_bmod] at amt1
  exact k nx p0 p1 a1' hs hc hst hm hw sq0 sq1 amt1 cast1

/-- Inside the range (`t_190a_c20`): token 0 between the current and upper prices, token 1
between the lower and current prices, each cast to `int128` and packed, and the pool liquidity
(low half of the word at `base + 3`) updated by `addDelta`. -/
theorem liquidity_amounts_inside {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World} {M : Memory}
    {sqrtP lo up d pid fees off len : U256}
    (hs : SFunc.RunSpine cert nd t_190a_c20 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = up :: lo :: sqrtP :: d :: amountsTail pid fees off len)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) (clean : sqrtP.toNat < 2 ^ 160)
    (k : ∀ nx (p0 p1 a0 a1 L : U256), SFunc.RunSpine cert nx t_179e_c21 none → nx.start.context = ctx →
      nx.start.state.stack = Nat.toU256 0x5a6bcfda :: Nat.toU256 0x5a6bcfda :: Nat.toU256 0x5a6bcfda ::
        (a0 <<< (Bytes.toU256 [128]).toNat).or (mask128W.and a1) :: amountsTail pid fees off len →
      nx.start.state.memory.ByteEq M →
      Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some p0.toNat →
      Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some p1.toNat →
      getAmount0DeltaSigned sqrtP.toNat p1.toNat (d.toInt.bmod (2 ^ 128)) = some a0.toInt →
      Blanc.CL.toInt128 a0.toInt = some a0.toInt →
      getAmount1DeltaSigned p0.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) = some a1.toInt →
      Blanc.CL.toInt128 a1.toInt = some a1.toInt →
      Blanc.CL.LiquidityMath.addDelta ((sget W ctx.recipient (M.wordAt 128 + 3)).toNat % 2 ^ 128)
        (d.toInt.bmod (2 ^ 128)) = some L.toNat →
      sget nx.start.state.world ctx.recipient (M.wordAt 128 + 3) =
        ((sget W ctx.recipient (M.wordAt 128 + 3)).and highMask128W).or (L.and mask128W) →
      WorldKeeps ctx.recipient [M.wordAt 128 + 3] W nx.start.state.world → SwapInputWalk F m G nx none) :
    SwapInputWalk F m G nd none := by
  dsimp only [t_190a_c20] at hs
  step_spine_all
  try norm_stack hst
  refine WithQuietPrefix.readCall (g := t_4158_c164) (entry := amountsEntry) amountsClosed
    rfl (amountsClosed 164 _ (by decide) rfl) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c164_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨p1, sq1, hst, hm⟩ := data
  dsimp only [t_1924_c20] at hs
  step_spine_all
  refine WithQuietPrefix.readCall (g := t_4527_c165) (entry := amountsEntry) amountsClosed
    rfl (amountsClosed 165 _ (by decide) rfl) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run _ st mem _ => (c165_spec (P := fun _ => True) clean
      (getSqrtPriceAtTick_lt sq1) run st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨a0, amt0, hst, hm⟩ := data
  dsimp only [t_18ed_c20_1] at hs
  step_spine_all
  refine WithQuietPrefix.readCall (g := t_3785_c160) (entry := amountsEntry) amountsClosed
    rfl (amountsClosed 160 _ (by decide) rfl) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c160_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨a0', ⟨rfl, cast0⟩, hst, hm⟩ := data
  dsimp only [t_192a_c20] at hs
  step_spine_all
  try norm_stack hst
  refine WithQuietPrefix.readCall (g := t_4158_c164) (entry := amountsEntry) amountsClosed
    rfl (amountsClosed 164 _ (by decide) rfl) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c164_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨p0, sq0, hst, hm⟩ := data
  dsimp only [t_1938_c20] at hs
  step_spine_all
  refine WithQuietPrefix.readCall (g := t_44ca_c166) (entry := amountsEntry) amountsClosed
    rfl (amountsClosed 166 _ (by decide) rfl) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run _ st mem _ => (c166_spec (P := fun _ => True) (getSqrtPriceAtTick_lt sq0)
      clean run st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨a1, amt1, hst, hm⟩ := data
  dsimp only [t_18ed_c20_2] at hs
  step_spine_all
  refine WithQuietPrefix.readCall (g := t_3785_c160) (entry := amountsEntry) amountsClosed
    rfl (amountsClosed 160 _ (by decide) rfl) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c160_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨a1', ⟨rfl, cast1⟩, hst, hm⟩ := data
  dsimp only [t_193d_c20] at hs
  step_spine_all
  try norm_stack hst
  rw [show (Bytes.toU256 [128]).toNat = 128 by decide, show Bytes.toU256 [3] = (3 : U256) by decide] at hst
  refine WithQuietPrefix.readCall (g := t_456e_c161) (entry := amountsEntry) amountsClosed
    rfl (amountsClosed 161 _ (by decide) rfl) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c161_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨L, add, hst, hm⟩ := data
  dsimp only [t_197c_c20] at hs
  step_spine_all
  try norm_stack hst
  refine liquidity_store (ks := [M.wordAt 128 + 3]) hs hc hst hm hw (List.mem_singleton_self _) ?_
  intro nx hs hc hst hm stored keeps
  have hw := rfl (a := nx.start.state.world)
  step_spine_all
  refine cpsStep_jump (f := t_18f6_c23) rfl hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_18f6_c23] at hs
  step_spine_all
  refine cpsStep_jump (f := t_179e_c21) rfl hs hc hst hm hw ?_
  intro nx hs hc hst hm hw'
  rw [← hw'] at stored keeps
  rw [toInt_sx15, Int.bmod_bmod] at amt0 amt1
  rw [toNat_and_mask128, Nat.mod_mod, toInt_sx15, Int.bmod_bmod] at add
  exact k nx p0 p1 a0' a1' L hs hc hst hm sq0 sq1 amt0 cast0 amt1 cast1 add stored keeps

/-- The principal delta `pd` of a liquidity change `d` on `[lo, up)` and the pool liquidity
update, from `W` to `W'`, at the pool's base slot `base`: none on a zero change; otherwise by the
current tick against the range (the three branches above). -/
def AmountsAt (a : Address) (base lo up d pd : U256) (W W' : World) : Prop :=
  let slot0 := sget W a base
  let tick := (Bytes.toU256 [2]).signextend (slot0 >>> (Bytes.toU256 [160]).toNat)
  let sqrtP := slot0.and mask160W
  ((Bytes.toU256 [15]).signextend d = 0 ∧ pd = 0 ∧ W' = W) ∨
  ((Bytes.toU256 [15]).signextend d ≠ 0 ∧
    ((tick.toInt < lo.toInt ∧ W' = W ∧ ∃ p0 p1 a0 : U256,
        Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some p0.toNat ∧
        Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some p1.toNat ∧
        getAmount0DeltaSigned p0.toNat p1.toNat (d.toInt.bmod (2 ^ 128)) = some a0.toInt ∧
        Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧ pd = a0 <<< (Bytes.toU256 [0x80]).toNat) ∨
    (¬ tick.toInt < lo.toInt ∧ tick.toInt < up.toInt ∧ ∃ p0 p1 a0 a1 L : U256,
        Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some p0.toNat ∧
        Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some p1.toNat ∧
        getAmount0DeltaSigned sqrtP.toNat p1.toNat (d.toInt.bmod (2 ^ 128)) = some a0.toInt ∧
        Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
        getAmount1DeltaSigned p0.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) = some a1.toInt ∧
        Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧
        Blanc.CL.LiquidityMath.addDelta ((sget W a (base + 3)).toNat % 2 ^ 128) (d.toInt.bmod (2 ^ 128)) =
          some L.toNat ∧
        sget W' a (base + 3) = ((sget W a (base + 3)).and highMask128W).or (L.and mask128W) ∧
        WorldKeeps a [base + 3] W W' ∧ pd = (a0 <<< (Bytes.toU256 [128]).toNat).or (mask128W.and a1)) ∨
    (¬ tick.toInt < lo.toInt ∧ ¬ tick.toInt < up.toInt ∧ W' = W ∧ ∃ p0 p1 a1 : U256,
        Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some p0.toNat ∧
        Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some p1.toNat ∧
        getAmount1DeltaSigned p0.toNat p1.toNat (d.toInt.bmod (2 ^ 128)) = some a1.toInt ∧
        Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ pd = mask128W.and a1)))

/-- From the principal branch `t_1794_c20` to the delta join `t_179e_c21`. -/
theorem liquidity_amounts_walk {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World} {M : Memory}
    {X lo up d pid fees off len : U256}
    (hs : SFunc.RunSpine cert nd t_1794_c20 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = X :: lo :: up :: d :: 0 :: amountsTail pid fees off len)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx (x y z pd : U256), SFunc.RunSpine cert nx t_179e_c21 none → nx.start.context = ctx →
      nx.start.state.stack = x :: y :: z :: pd :: amountsTail pid fees off len →
      nx.start.state.memory.ByteEq M → AmountsAt ctx.recipient (M.wordAt 128) lo up d pd W nx.start.state.world →
      SwapInputWalk F m G nx none) :
    SwapInputWalk F m G nd none := by
  dsimp only [t_1794_c20] at hs
  step_spine_all
  apply cpsStep_branch hs hc hst hm hw
  · intro nx zero hs hc hst hm hw
    exact k nx lo up d 0 hs hc hst hm (Or.inl ⟨zero, rfl, hw⟩)
  · intro nx nonzero hs hc hst hm hw
    dsimp only [t_1898_c20] at hs
    step_spine_all
    try norm_stack hst
    rw [show (Bytes.toU256 [128]).toNat = 128 by decide] at hst
    have clean : ((sget W ctx.recipient (M.wordAt 128)).and mask160W).toNat < 2 ^ 160 := by
      rw [toNat_and_mask160]; exact Nat.mod_lt _ (by decide)
    apply cpsStep_branch hs hc hst hm hw
    · intro nx below hs hc hst hm hw
      have lt := U256.sltCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp below)
      refine liquidity_amounts_below hs hc hst hm hw ?_
      intro nx p0 p1 a0 hs hc hst hm hw sq0 sq1 amt cast
      exact k nx _ _ _ _ hs hc hst hm (Or.inr ⟨nonzero, Or.inl ⟨lt, hw, p0, p1, a0, sq0, sq1, amt, cast, rfl⟩⟩)
    · intro nx notBelow hs hc hst hm hw
      have ge : ¬ _ := fun h => notBelow (U256.eqCheck_eq_zero_iff.mpr (fun e => (U256.sltCheck_ne_zero_iff.mpr h) e))
      dsimp only [t_18fe_c20] at hs
      step_spine_all
      try norm_stack hst
      apply cpsStep_branch hs hc hst hm hw
      · intro nx inside hs hc hst hm hw
        have lt := U256.sltCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp inside).symm
        refine liquidity_amounts_inside hs hc hst hm hw clean ?_
        intro nx p0 p1 a0 a1 L hs hc hst hm sq0 sq1 amt0 cast0 amt1 cast1 add stored keeps
        exact k nx _ _ _ _ hs hc hst hm (Or.inr ⟨nonzero, Or.inr (Or.inl ⟨ge, lt, p0, p1, a0, a1, L, sq0, sq1,
          amt0, cast0, amt1, cast1, add, stored, keeps, rfl⟩)⟩)
      · intro nx above hs hc hst hm hw
        have notLt : ¬ _ := fun h => (U256.sltCheck_ne_zero_iff.mpr h) (U256.eqCheck_ne_zero_iff.mp above).symm
        refine liquidity_amounts_above hs hc hst hm hw ?_
        intro nx p0 p1 a1 hs hc hst hm hw sq0 sq1 amt cast
        exact k nx _ _ _ _ hs hc hst hm (Or.inr ⟨nonzero, Or.inr (Or.inr ⟨ge, notLt, hw, p0, p1, a1, sq0, sq1,
          amt, cast, rfl⟩)⟩)

/-! ### Forward execution of the deployed TickMath helper -/

open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

/-- The TickMath abs-tick domain check, with the actual successful fall-through. -/
theorem tickMath_domain_forward {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {x ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (x :: ret :: S) m G c)
    (valid : U256.gtCheck (c164A x) (Bytes.toU256 [13, 137, 232]) = 0)
    (gas : c + 55 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ t, Sh W t (c164A x :: ret :: c164T x :: S) m G (c + 55) →
      Reach ⟨0x416f, ctx, t⟩ P) :
    Reach ⟨0x4158, ctx, s⟩ P := by
  let tick := c164T x
  let mask := c164M x
  let absolute := c164A x
  refine h.jumpdest hc (pc := 0x4158) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x4159) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 2
    (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.binLow hc (pc := 0x415b) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) tick rfl
    (c + 9) (by omega) fun _ h9 => ?_
  refine h9.swap hc (pc := 0x415c) 0 (S' := ret :: tick :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 12) (by omega) fun _ h12 => ?_
  refine h12.dup hc (pc := 0x415d) 1 (v := tick) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 15) (by omega) fun _ h15 => ?_
  refine h15.push hc (pc := 0x415e) [0xff] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0xff
    (c + 18) rfl (by omega) fun _ h18 => ?_
  refine h18.sar hc (pc := 0x4160) (nextAt_trie (by decide +kernel)) (forks_opcodes _ fork).2
    (by omega) (by simp only [List.length_cons]; omega) mask rfl
    (c + 21) (by omega) fun _ h21 => ?_
  refine h21.dup hc (pc := 0x4161) 2 (v := tick) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 24) (by omega) fun _ h24 => ?_
  refine h24.dup hc (pc := 0x4162) 1 (v := mask) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 27) (by omega) fun _ h27 => ?_
  refine h27.bin hc (pc := 0x4163) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (mask + tick) rfl
    (c + 30) (by omega) fun _ h30 => ?_
  refine h30.bin hc (pc := 0x4164) (op := .xor) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) absolute rfl
    (c + 33) (by omega) fun _ h33 => ?_
  refine h33.push hc (pc := 0x4165) [0x0d, 0x89, 0xe8] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    (Bytes.toU256 [13, 137, 232]) (c + 36) rfl (by omega) fun _ h36 => ?_
  refine h36.dup hc (pc := 0x4169) 1 (v := absolute) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 39) (by omega) fun _ h39 => ?_
  refine h39.bin hc (pc := 0x416a) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0 valid
    (c + 42) (by omega) fun _ h42 => ?_
  refine h42.push hc (pc := 0x416b) [0x44, 0x9e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x449e
    (c + 45) rfl (by omega) fun _ h45 => ?_
  exact h45.jumpi_fall hc (pc := 0x416e) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 55) (by omega) k

/-- Seed the ladder with the low bit of the absolute tick. -/
theorem tickMath_seed_forward {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {x ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code)
    (h : Sh W s (c164A x :: ret :: c164T x :: S) m G c)
    (gas : c + 35 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ t, Sh W t (c164A x :: c164T x :: c164p0 x :: 0xffffffff :: ret :: S) m G (c + 35) →
      Reach ⟨0x41a1, ctx, t⟩ P) :
    Reach ⟨0x416f, ctx, s⟩ P := by
  let tick := c164T x
  let absolute := c164A x
  let multiplier := Bytes.toU256 [1, 255, 252, 185, 51, 189, 111, 173, 55, 170, 45, 22, 45, 26, 89, 64, 1]
  let one128 := Bytes.toU256 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  refine h.push hc (pc := 0x416f) [0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xffffffff (c + 3) rfl (by omega) fun _ h3 => ?_
  refine h3.swap hc (pc := 0x4174) 1 (S' := ret :: absolute :: 0xffffffff :: tick :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 6) (by omega) fun _ h6 => ?_
  refine h6.swap hc (pc := 0x4175) 2 (S' := tick :: absolute :: 0xffffffff :: ret :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 9) (by omega) fun _ h9 => ?_
  refine h9.push hc (pc := 0x4176) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 1
    (c + 12) rfl (by omega) fun _ h12 => ?_
  refine h12.dup hc (pc := 0x4178) 2 (v := absolute) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 15) (by omega) fun _ h15 => ?_
  refine h15.bin hc (pc := 0x4179) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (absolute.and 1) rfl
    (c + 18) (by omega) fun _ h18 => ?_
  refine h18.push hc (pc := 0x417a)
    [0x01, 0xff, 0xfc, 0xb9, 0x33, 0xbd, 0x6f, 0xad, 0x37, 0xaa, 0x2d, 0x16, 0x2d, 0x1a, 0x59, 0x40, 0x01]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    multiplier (c + 21) rfl (by omega) fun _ h21 => ?_
  refine h21.binLow hc (pc := 0x418c) (op := .mul) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (multiplier * absolute.and 1) rfl
    (c + 26) (by omega) fun _ h26 => ?_
  refine h26.push hc (pc := 0x418d) [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    one128 (c + 29) rfl (by omega) fun _ h29 => ?_
  refine h29.bin hc (pc := 0x419f) (op := .xor) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c164p0 x) rfl
    (c + 32) (by omega) fun _ h32 => ?_
  exact h32.swap hc (pc := 0x41a0) 1 (S' := absolute :: tick :: c164p0 x :: 0xffffffff :: ret :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 35) (by omega) k

/-- Reach the first conditional TickMath multiplication after validating the tick
and seeding the price accumulator. This prefix preserves memory and world. -/
theorem tickMath_entry_forward {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {x ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (x :: ret :: S) m G c)
    (valid : U256.gtCheck (c164A x) (Bytes.toU256 [13, 137, 232]) = 0)
    (gas : c + 90 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ t, Sh W t (c164A x :: c164T x :: c164p0 x :: 0xffffffff :: ret :: S) m G (c + 90) →
      Reach ⟨0x41a1, ctx, t⟩ P) :
    Reach ⟨0x4158, ctx, s⟩ P := by
  refine tickMath_domain_forward hc fork h valid (by omega) room fun _ checked => ?_
  exact tickMath_seed_forward hc checked (by omega) room fun t ready =>
    k t (ready.regas (G' := G) (c' := c + 90) (by omega) (by omega))

/-- The common bit-test layout. The first instruction is the mask PUSH.
Any entry JUMPDEST is accounted for by the caller. -/
private structure TickBitTest where
  pc : Nat
  mask : Bytes
  target : Bytes
  taken : Nat
  join : Nat

private def TickBitTest.dupPc (b : TickBitTest) : Nat := b.pc + b.mask.length + 1
private def TickBitTest.andPc (b : TickBitTest) : Nat := b.dupPc + 1
private def TickBitTest.pushPc (b : TickBitTest) : Nat := b.andPc + 1
private def TickBitTest.jumpPc (b : TickBitTest) : Nat := b.pushPc + b.target.length + 1

private structure TickBitTest.Checked (b : TickBitTest) : Prop where
  maskSize : b.mask.length ≤ 32
  maskNonempty : b.mask ≠ []
  maskOp : nextAt code b.pc (.push b.mask maskSize) = true
  dupOp : nextAt code b.dupPc (.plain (.dup 1)) = true
  andOp : nextAt code b.andPc (.plain .and) = true
  targetSize : b.target.length ≤ 32
  targetNonempty : b.target ≠ []
  targetOp : nextAt code b.pushPc (.push b.target targetSize) = true
  jumpOp : jumpAt code b.jumpPc .jumpi = true
  takenAddress : b.target.toU256.toNat = b.taken
  takenValid : jumpdestOk code b.target.toU256.toNat = true
  fallAddress : b.jumpPc + 1 = b.join

private theorem tickMath_bit_test_forward (b : TickBitTest) (d : b.Checked)
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (A :: T :: p :: S) m G c)
    (gas : c + 22 ≤ G) (room : S.length + 5 < 1024)
    (fall : ∀ t, A.and b.mask.toU256 = 0 →
      Sh W t (A :: T :: p :: S) m G (c + 22) → Reach ⟨b.join, ctx, t⟩ P)
    (taken : ∀ t, A.and b.mask.toU256 ≠ 0 →
      Sh W t (A :: T :: p :: S) m G (c + 22) → Reach ⟨b.taken, ctx, t⟩ P) :
    Reach ⟨b.pc, ctx, s⟩ P := by
  refine h.push hc (pc := b.pc) b.mask d.maskSize d.maskOp d.maskNonempty
    (by omega) (by simp only [List.length_cons]; omega) b.mask.toU256
    (c + 3) rfl (by omega) fun _ h3 => ?_
  refine h3.dup hc (pc := b.dupPc) 1 (v := A) rfl d.dupOp
    (by omega) (by simp only [List.length_cons]; omega) (c + 6) (by omega) fun _ h6 => ?_
  refine h6.bin hc (pc := b.andPc) (op := .and) rfl d.andOp
    (by omega) (by simp only [List.length_cons]; omega) (A.and b.mask.toU256) rfl
    (c + 9) (by omega) fun _ h9 => ?_
  refine h9.push hc (pc := b.pushPc) b.target d.targetSize d.targetOp d.targetNonempty
    (by omega) (by simp only [List.length_cons]; omega) b.target.toU256
    (c + 12) rfl (by omega) fun _ h12 => ?_
  by_cases clear : A.and b.mask.toU256 = 0
  · refine (h12.snd_eq clear).jumpi_fall hc (pc := b.jumpPc) d.jumpOp
      (by omega) (c + 22) (by omega) fun t ready => ?_
    rw [d.fallAddress]
    exact fall t clear ready
  · exact h12.jumpi_taken hc (pc := b.jumpPc) d.jumpOp clear d.takenValid
      (by omega) b.taken (c + 22) d.takenAddress (by omega) fun t ready => taken t clear ready

/-- The same product and return sequence follows all three shuffle layouts.
`n` picks the final swap and `out` describes its result. -/
private structure TickBitProduct where
  mulPc : Nat
  n : Fin 16
  back : Bytes
  join : Nat

private def TickBitProduct.shiftPushPc (m : TickBitProduct) : Nat := m.mulPc + 1
private def TickBitProduct.shrPc (m : TickBitProduct) : Nat := m.shiftPushPc + 1 + 1
private def TickBitProduct.swapPc (m : TickBitProduct) : Nat := m.shrPc + 1
private def TickBitProduct.backPushPc (m : TickBitProduct) : Nat := m.swapPc + 1
private def TickBitProduct.jumpPc (m : TickBitProduct) : Nat := m.backPushPc + m.back.length + 1

private structure TickBitProduct.Checked (m : TickBitProduct) : Prop where
  mulOp : nextAt code m.mulPc (.plain .mul) = true
  shiftPushOp : nextAt code m.shiftPushPc (.push [0x80] (by decide)) = true
  shrOp : nextAt code m.shrPc (.plain .shr) = true
  swapOp : nextAt code m.swapPc (.plain (.swap m.n)) = true
  backSize : m.back.length ≤ 32
  backNonempty : m.back ≠ []
  backOp : nextAt code m.backPushPc (.push m.back backSize) = true
  jumpOp : jumpAt code m.jumpPc .jump = true
  joinAddress : m.back.toU256.toNat = m.join
  joinValid : jumpdestOk code m.back.toU256.toNat = true

private theorem tickMath_bit_product_forward (b : TickBitProduct) (d : b.Checked)
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {x y price : U256} {R : List U256} {out : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (x :: y :: R) m G c) (gas : c + 25 ≤ G)
    (room : R.length < 1022) (outRoom : out.length < 1024)
    (value : (x * y) >>> (Bytes.toU256 [0x80]).toNat = price)
    (swap : Jaune.List.swap (price :: R) b.n.val = some out)
    (k : ∀ t, Sh W t out m G (c + 25) → Reach ⟨b.join, ctx, t⟩ P) :
    Reach ⟨b.mulPc, ctx, s⟩ P := by
  refine h.binLow hc (pc := b.mulPc) (op := .mul) rfl d.mulOp
    (by omega) (by omega) (x * y) rfl (c + 5) (by omega) fun _ h5 => ?_
  refine h5.push hc (pc := b.shiftPushPc) [0x80] (by decide) d.shiftPushOp
    (by decide) (by omega) (by simp only [List.length_cons]; omega) (Bytes.toU256 [0x80])
    (c + 8) rfl (by omega) fun _ h8 => ?_
  refine h8.shrv hc (pc := b.shrPc) d.shrOp shifts
    (by omega) (by omega) price value (c + 11) (by omega) fun _ h11 => ?_
  refine h11.swap hc (pc := b.swapPc) b.n (S' := out) swap d.swapOp
    (by omega) (c + 14) (by omega) fun _ h14 => ?_
  refine h14.push hc (pc := b.backPushPc) b.back d.backSize d.backOp d.backNonempty
    (by omega) outRoom b.back.toU256 (c + 17) rfl (by omega) fun _ h17 => ?_
  exact h17.jump hc (pc := b.jumpPc) d.jumpOp d.joinValid
    (by omega) b.join (c + 25) d.joinAddress (by omega) k

private def tickMathBitCost (A bit : U256) (productCost : Nat) : Nat :=
  if A.and bit = 0 then 22 else 22 + productCost

private theorem tickMathBitCost_le (A bit : U256) (productCost : Nat) :
    tickMathBitCost A bit productCost ≤ 22 + productCost := by
  unfold tickMathBitCost
  split <;> omega

/-- Common test and reunion around a supplied multiplying branch. -/
private theorem tickMath_bit_forward (b : TickBitTest) (d : b.Checked) (factor : U256)
    (productCost : Nat)
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (A :: T :: p :: S) m G c)
    (gas : c + tickMathBitCost A b.mask.toU256 productCost ≤ G) (room : S.length + 5 < 1024)
    (product : ∀ u, Sh W u (A :: T :: p :: S) m G (c + 22) →
      c + 22 + productCost ≤ G →
      (∀ t, Sh W t (A :: T :: ((factor * p) >>> (Bytes.toU256 [0x80]).toNat) :: S)
        m G (c + 22 + productCost) → Reach ⟨b.join, ctx, t⟩ P) → Reach ⟨b.taken, ctx, u⟩ P)
    (k : ∀ t, Sh W t (A :: T :: fwdStepU A p (b.mask.toU256, factor) :: S)
      m G (c + tickMathBitCost A b.mask.toU256 productCost) → Reach ⟨b.join, ctx, t⟩ P) :
    Reach ⟨b.pc, ctx, s⟩ P := by
  have testGas : c + 22 ≤ G := by
    unfold tickMathBitCost at gas
    split at gas <;> omega
  refine tickMath_bit_test_forward b d hc h testGas room ?_ ?_
  · intro t clear ht
    apply k t
    simpa only [fwdStepU, tickMathBitCost, ite_eq_left clear] using ht
  · intro u set hu
    have productGas : c + 22 + productCost ≤ G := by
      simp only [tickMathBitCost, ite_eq_right set] at gas
      omega
    refine product u hu productGas fun t ht => k t ?_
    have gasEq : c + 22 + productCost = c + (22 + productCost) := by omega
    simp only [fwdStepU, tickMathBitCost, ite_eq_right set]
    exact gasEq ▸ ht

/-- The taken branch for bits 1 through 17, including its leading JUMPDEST. -/
private theorem tickMath_bit_swap2_forward (b : TickBitProduct) (d : b.Checked)
    (pc : Nat) (factor : Bytes) (size : factor.length ≤ 32) (nonempty : factor ≠ [])
    (dest : jumpAt code pc .jumpdest = true)
    (swapOp : nextAt code (pc + 1) (.plain (.swap 1)) = true)
    (factorOp : nextAt code (pc + 1 + 1) (.push factor size) = true)
    (mulAddress : pc + 1 + 1 + factor.length + 1 = b.mulPc) (swapIndex : b.n = 1)
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + 32 ≤ G) (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t
      (A :: T :: ((factor.toU256 * p) >>> (Bytes.toU256 [0x80]).toNat) :: S)
      m G (c + 32) → Reach ⟨b.join, ctx, t⟩ P) : Reach ⟨pc, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := pc) dest (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := pc + 1) 1 (S' := p :: T :: A :: S) rfl swapOp
    (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := pc + 1 + 1) factor size factorOp nonempty
    (by omega) (by simp only [List.length_cons]; omega) factor.toU256
    (c + 7) rfl (by omega) fun u h7 => ?_
  rw [mulAddress]
  refine tickMath_bit_product_forward (out := A :: T :: _ :: S) b d hc shifts h7 (by omega)
    (by change S.length + 2 < 1022; omega) (by change S.length + 3 < 1024; omega) rfl
    (by rw [swapIndex]; rfl) fun t ht => k t ?_
  have gasEq : c + 7 + 25 = c + 32 := by omega
  exact gasEq ▸ ht

/-- The taken branch for bit 18 starts with PUSH, SWAP1 and SWAP3. -/
private theorem tickMath_bit_swap1_swap3_forward (b : TickBitProduct) (d : b.Checked)
    (pc : Nat) (factor : Bytes) (size : factor.length ≤ 32) (nonempty : factor ≠ [])
    (dest : jumpAt code pc .jumpdest = true)
    (factorOp : nextAt code (pc + 1) (.push factor size) = true)
    (swap1Op : nextAt code (pc + 1 + factor.length + 1) (.plain (.swap 0)) = true)
    (swap3Op : nextAt code (pc + 1 + factor.length + 1 + 1) (.plain (.swap 2)) = true)
    (mulAddress : pc + 1 + factor.length + 1 + 1 + 1 = b.mulPc) (swapIndex : b.n = 1)
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + 35 ≤ G) (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t
      (A :: T :: ((factor.toU256 * p) >>> (Bytes.toU256 [0x80]).toNat) :: S)
      m G (c + 35) → Reach ⟨b.join, ctx, t⟩ P) : Reach ⟨pc, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := pc) dest (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := pc + 1) factor size factorOp nonempty
    (by omega) (by simp only [List.length_cons]; omega) factor.toU256
    (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.swap hc (pc := pc + 1 + factor.length + 1) 0
    (S' := A :: factor.toU256 :: T :: p :: S) rfl swap1Op
    (by omega) (c + 7) (by omega) fun _ h7 => ?_
  refine h7.swap hc (pc := pc + 1 + factor.length + 1 + 1) 2
    (S' := p :: factor.toU256 :: T :: A :: S) rfl swap3Op
    (by omega) (c + 10) (by omega) fun u h10 => ?_
  rw [mulAddress]
  refine tickMath_bit_product_forward (out := A :: T :: _ :: S) b d hc shifts h10 (by omega)
    (by change S.length + 2 < 1022; omega) (by change S.length + 3 < 1024; omega)
    (congrArg (fun q : U256 => q >>> (Bytes.toU256 [0x80]).toNat) (toU256_mul_comm _ _))
    (by rw [swapIndex]; rfl) fun t ht => k t ?_
  have gasEq : c + 10 + 25 = c + 35 := by omega
  exact gasEq ▸ ht

private def tickMathFinalBitCost (A : U256) : Nat :=
  if A.and (Bytes.toU256 [0x08, 0x00, 0x00]) = 0 then 20 else 55

private theorem tickMathFinalBitCost_le (A : U256) : tickMathFinalBitCost A ≤ 55 := by
  unfold tickMathFinalBitCost
  split <;> omega

/-- Bit 19 consumes the absolute tick on both routes, so c81 starts with the signed tick. -/
private theorem tickMath_finalBit_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + tickMathFinalBitCost A ≤ G)
    (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (T :: fwdStepU A p (Bytes.toU256 [0x08, 0x00, 0x00],
      Bytes.toU256 [0x04, 0x8a, 0x17, 0x03, 0x91, 0xf7, 0xdc, 0x42, 0x44, 0x4e, 0x8f, 0xa2]) :: S)
      m G (c + tickMathFinalBitCost A) → Reach ⟨0x425a, ctx, t⟩ P) :
    Reach ⟨0x4250, ctx, s⟩ P := by
  let bit := Bytes.toU256 [0x08, 0x00, 0x00]
  let factor := Bytes.toU256 [0x04, 0x8a, 0x17, 0x03, 0x91, 0xf7, 0xdc, 0x42, 0x44, 0x4e, 0x8f, 0xa2]
  have testGas : c + 20 ≤ G := by
    unfold tickMathFinalBitCost at gas
    split at gas <;> omega
  refine h.jumpdest hc (pc := 0x4250) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x4251) [0x08, 0x00, 0x00] (by decide)
    (GasUnlock.nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons]; omega) bit (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.bin hc (pc := 0x4255) (op := .and) rfl (GasUnlock.nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (A.and bit) (U256.and_comm _ _)
    (c + 7) (by omega) fun _ h7 => ?_
  refine h7.push hc (pc := 0x4256) [0x42, 0x8f] (by decide)
    (GasUnlock.nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons]; omega) 0x428f (c + 10) rfl (by omega) fun _ h10 => ?_
  by_cases clear : A.and bit = 0
  · refine (h10.snd_eq clear).jumpi_fall hc (pc := 0x4259) (GasUnlock.jumpAt_trie (by decide +kernel))
      (by omega) (c + 20) (by omega) fun t ht => k t ?_
    have clear' : A.and (Bytes.toU256 [0x08, 0x00, 0x00]) = 0 := clear
    simpa only [fwdStepU, tickMathFinalBitCost, ite_eq_left clear'] using ht
  · have setGas : c + 55 ≤ G := by
      change c + (if A.and bit = 0 then 20 else 55) ≤ G at gas
      simpa only [ite_eq_right clear] using gas
    refine h10.jumpi_taken hc (pc := 0x4259) (GasUnlock.jumpAt_trie (by decide +kernel))
      clear (by decide +kernel) (by omega) 0x428f (c + 20) rfl (by omega) fun _ h20 => ?_
    refine h20.jumpdest hc (pc := 0x428f) (GasUnlock.jumpAt_trie (by decide +kernel))
      (by omega) (c + 21) (by omega) fun _ h21 => ?_
    refine h21.push hc (pc := 0x4290)
      [0x04, 0x8a, 0x17, 0x03, 0x91, 0xf7, 0xdc, 0x42, 0x44, 0x4e, 0x8f, 0xa2] (by decide)
      (GasUnlock.nextAt_trie (by decide +kernel)) (by decide) (by omega)
      (by simp only [List.length_cons]; omega) factor (c + 24) rfl (by omega) fun _ h24 => ?_
    refine h24.swap hc (pc := 0x429d) 0 (S' := T :: factor :: p :: S)
      rfl (GasUnlock.nextAt_trie (by decide +kernel)) (by omega) (c + 27) (by omega) fun _ h27 => ?_
    refine h27.swap hc (pc := 0x429e) 1 (S' := p :: factor :: T :: S)
      rfl (GasUnlock.nextAt_trie (by decide +kernel)) (by omega) (c + 30) (by omega) fun u h30 => ?_
    let b : TickBitProduct := ⟨0x429f, 0, [0x42, 0x5a], 0x425a⟩
    have d : b.Checked :=
      { mulOp := GasUnlock.nextAt_trie (pc := 0x429f) (n := (.plain .mul)) (by decide +kernel)
        shiftPushOp := GasUnlock.nextAt_trie (pc := 0x42a0) (n := (.push [0x80] (by decide))) (by decide +kernel)
        shrOp := GasUnlock.nextAt_trie (pc := 0x42a2) (n := (.plain .shr)) (by decide +kernel)
        swapOp := GasUnlock.nextAt_trie (pc := 0x42a3) (n := (.plain (.swap 0))) (by decide +kernel)
        backSize := by decide
        backNonempty := by decide
        backOp := GasUnlock.nextAt_trie (pc := 0x42a4) (n := (.push [0x42, 0x5a] (by decide))) (by decide +kernel)
        jumpOp := GasUnlock.jumpAt_trie (pc := 0x42a7) (j := .jump) (by decide +kernel)
        joinAddress := by
          change (Bytes.toU256 [0x42, 0x5a]).toNat = 0x425a
          decide
        joinValid := (show jumpdestOk code (0x425a : U256).toNat = true by decide +kernel) }
    refine tickMath_bit_product_forward (out := T :: _ :: S) b d hc shifts h30 (by omega)
      (by change S.length + 1 < 1022; omega) (by change S.length + 2 < 1024; omega)
      (congrArg (fun q : U256 => q >>> (Bytes.toU256 [0x80]).toNat) (toU256_mul_comm p factor))
      (by rfl) fun t ht => k t ?_
    have gasEq : c + 30 + 25 = c + 55 := by omega
    have clear' : A.and (Bytes.toU256 [0x08, 0x00, 0x00]) ≠ 0 := clear
    simp only [fwdStepU, tickMathFinalBitCost, ite_eq_right clear']
    exact gasEq ▸ ht

private def tickMathLadderTest1 : TickBitTest :=
  ⟨0x41a1, [0x02], [0x44, 0x82], 0x4482, 0x41a9⟩
private theorem tickMathLadderTestChecked1 : tickMathLadderTest1.Checked :=
  { maskSize := by decide
    maskNonempty := by decide
    maskOp := GasUnlock.nextAt_trie (pc := 0x41a1) (n := (.push [0x02] (by decide))) (by decide +kernel)
    dupOp := GasUnlock.nextAt_trie (pc := 0x41a3) (n := (.plain (.dup 1))) (by decide +kernel)
    andOp := GasUnlock.nextAt_trie (pc := 0x41a4) (n := (.plain .and)) (by decide +kernel)
    targetSize := by decide
    targetNonempty := by decide
    targetOp := GasUnlock.nextAt_trie (pc := 0x41a5) (n := (.push [0x44, 0x82] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x41a8) (j := .jumpi) (by decide +kernel)
    takenAddress := rfl
    takenValid := (show jumpdestOk code (0x4482 : U256).toNat = true by decide +kernel)
    fallAddress := rfl }
private def tickMathLadderProduct1 : TickBitProduct :=
  ⟨0x4495, 1, [0x41, 0xa9], 0x41a9⟩
private theorem tickMathLadderProductChecked1 : tickMathLadderProduct1.Checked :=
  { mulOp := GasUnlock.nextAt_trie (pc := 0x4495) (n := (.plain .mul)) (by decide +kernel)
    shiftPushOp := GasUnlock.nextAt_trie (pc := 0x4496) (n := (.push [0x80] (by decide))) (by decide +kernel)
    shrOp := GasUnlock.nextAt_trie (pc := 0x4498) (n := (.plain .shr)) (by decide +kernel)
    swapOp := GasUnlock.nextAt_trie (pc := 0x4499) (n := (.plain (.swap 1))) (by decide +kernel)
    backSize := by decide
    backNonempty := by decide
    backOp := GasUnlock.nextAt_trie (pc := 0x449a) (n := (.push [0x41, 0xa9] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x449d) (j := .jump) (by decide +kernel)
    joinAddress := rfl
    joinValid := (show jumpdestOk code (0x41a9 : U256).toNat = true by decide +kernel) }
private def tickMathLadderFactor1 : Bytes := [0xff, 0xf9, 0x72, 0x72, 0x37, 0x3d, 0x41, 0x32, 0x59, 0xa4, 0x69, 0x90, 0x58, 0x0e, 0x21, 0x3a]
private def tickMathLadderCost1 (A : U256) : Nat := tickMathBitCost A tickMathLadderTest1.mask.toU256 32

private theorem tickMathLadderCostLe1 (A : U256) : tickMathLadderCost1 A ≤ 54 := by
  have h := tickMathBitCost_le A tickMathLadderTest1.mask.toU256 32
  unfold tickMathLadderCost1
  omega

private theorem tickMathLadderStep1
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + tickMathLadderCost1 A ≤ G)
    (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepU A p (tickMathLadderTest1.mask.toU256, tickMathLadderFactor1.toU256) :: S)
      m G (c + tickMathLadderCost1 A) → Reach ⟨0x41a9, ctx, t⟩ P) :
    Reach ⟨0x41a1, ctx, s⟩ P := by
  unfold tickMathLadderCost1 at gas k
  refine tickMath_bit_forward tickMathLadderTest1 tickMathLadderTestChecked1 tickMathLadderFactor1.toU256 32
    hc h (by omega) room ?_ ?_
  · intro u hu productGas kp
    exact tickMath_bit_swap2_forward tickMathLadderProduct1 tickMathLadderProductChecked1
      0x4482 tickMathLadderFactor1 (by decide +kernel) (by decide +kernel)
      (GasUnlock.jumpAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (by decide +kernel) rfl hc shifts hu (by omega) room kp
  · intro t ht
    exact k t ht

private def tickMathLadderTest2 : TickBitTest :=
  ⟨0x41aa, [0x04], [0x44, 0x66], 0x4466, 0x41b2⟩
private theorem tickMathLadderTestChecked2 : tickMathLadderTest2.Checked :=
  { maskSize := by decide
    maskNonempty := by decide
    maskOp := GasUnlock.nextAt_trie (pc := 0x41aa) (n := (.push [0x04] (by decide))) (by decide +kernel)
    dupOp := GasUnlock.nextAt_trie (pc := 0x41ac) (n := (.plain (.dup 1))) (by decide +kernel)
    andOp := GasUnlock.nextAt_trie (pc := 0x41ad) (n := (.plain .and)) (by decide +kernel)
    targetSize := by decide
    targetNonempty := by decide
    targetOp := GasUnlock.nextAt_trie (pc := 0x41ae) (n := (.push [0x44, 0x66] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x41b1) (j := .jumpi) (by decide +kernel)
    takenAddress := rfl
    takenValid := (show jumpdestOk code (0x4466 : U256).toNat = true by decide +kernel)
    fallAddress := rfl }
private def tickMathLadderProduct2 : TickBitProduct :=
  ⟨0x4479, 1, [0x41, 0xb2], 0x41b2⟩
private theorem tickMathLadderProductChecked2 : tickMathLadderProduct2.Checked :=
  { mulOp := GasUnlock.nextAt_trie (pc := 0x4479) (n := (.plain .mul)) (by decide +kernel)
    shiftPushOp := GasUnlock.nextAt_trie (pc := 0x447a) (n := (.push [0x80] (by decide))) (by decide +kernel)
    shrOp := GasUnlock.nextAt_trie (pc := 0x447c) (n := (.plain .shr)) (by decide +kernel)
    swapOp := GasUnlock.nextAt_trie (pc := 0x447d) (n := (.plain (.swap 1))) (by decide +kernel)
    backSize := by decide
    backNonempty := by decide
    backOp := GasUnlock.nextAt_trie (pc := 0x447e) (n := (.push [0x41, 0xb2] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x4481) (j := .jump) (by decide +kernel)
    joinAddress := rfl
    joinValid := (show jumpdestOk code (0x41b2 : U256).toNat = true by decide +kernel) }
private def tickMathLadderFactor2 : Bytes := [0xff, 0xf2, 0xe5, 0x0f, 0x5f, 0x65, 0x69, 0x32, 0xef, 0x12, 0x35, 0x7c, 0xf3, 0xc7, 0xfd, 0xcc]
private def tickMathLadderCost2 (A : U256) : Nat := 1 + tickMathBitCost A tickMathLadderTest2.mask.toU256 32

private theorem tickMathLadderCostLe2 (A : U256) : tickMathLadderCost2 A ≤ 55 := by
  have h := tickMathBitCost_le A tickMathLadderTest2.mask.toU256 32
  unfold tickMathLadderCost2
  omega

private theorem tickMathLadderStep2
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + tickMathLadderCost2 A ≤ G)
    (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepU A p (tickMathLadderTest2.mask.toU256, tickMathLadderFactor2.toU256) :: S)
      m G (c + tickMathLadderCost2 A) → Reach ⟨0x41b2, ctx, t⟩ P) :
    Reach ⟨0x41a9, ctx, s⟩ P := by
  unfold tickMathLadderCost2 at gas k
  refine h.jumpdest hc (pc := 0x41a9) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ hd => ?_
  refine tickMath_bit_forward tickMathLadderTest2 tickMathLadderTestChecked2 tickMathLadderFactor2.toU256 32
    hc hd (by omega) room ?_ ?_
  · intro u hu productGas kp
    exact tickMath_bit_swap2_forward tickMathLadderProduct2 tickMathLadderProductChecked2
      0x4466 tickMathLadderFactor2 (by decide +kernel) (by decide +kernel)
      (GasUnlock.jumpAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (by decide +kernel) rfl hc shifts hu (by omega) room kp
  · intro t ht
    have gasEq : c + 1 + tickMathBitCost A tickMathLadderTest2.mask.toU256 32 =
        c + (1 + tickMathBitCost A tickMathLadderTest2.mask.toU256 32) := by omega
    exact k t (gasEq ▸ ht)

private def tickMathLadderTest3 : TickBitTest :=
  ⟨0x41b3, [0x08], [0x44, 0x4a], 0x444a, 0x41bb⟩
private theorem tickMathLadderTestChecked3 : tickMathLadderTest3.Checked :=
  { maskSize := by decide
    maskNonempty := by decide
    maskOp := GasUnlock.nextAt_trie (pc := 0x41b3) (n := (.push [0x08] (by decide))) (by decide +kernel)
    dupOp := GasUnlock.nextAt_trie (pc := 0x41b5) (n := (.plain (.dup 1))) (by decide +kernel)
    andOp := GasUnlock.nextAt_trie (pc := 0x41b6) (n := (.plain .and)) (by decide +kernel)
    targetSize := by decide
    targetNonempty := by decide
    targetOp := GasUnlock.nextAt_trie (pc := 0x41b7) (n := (.push [0x44, 0x4a] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x41ba) (j := .jumpi) (by decide +kernel)
    takenAddress := rfl
    takenValid := (show jumpdestOk code (0x444a : U256).toNat = true by decide +kernel)
    fallAddress := rfl }
private def tickMathLadderProduct3 : TickBitProduct :=
  ⟨0x445d, 1, [0x41, 0xbb], 0x41bb⟩
private theorem tickMathLadderProductChecked3 : tickMathLadderProduct3.Checked :=
  { mulOp := GasUnlock.nextAt_trie (pc := 0x445d) (n := (.plain .mul)) (by decide +kernel)
    shiftPushOp := GasUnlock.nextAt_trie (pc := 0x445e) (n := (.push [0x80] (by decide))) (by decide +kernel)
    shrOp := GasUnlock.nextAt_trie (pc := 0x4460) (n := (.plain .shr)) (by decide +kernel)
    swapOp := GasUnlock.nextAt_trie (pc := 0x4461) (n := (.plain (.swap 1))) (by decide +kernel)
    backSize := by decide
    backNonempty := by decide
    backOp := GasUnlock.nextAt_trie (pc := 0x4462) (n := (.push [0x41, 0xbb] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x4465) (j := .jump) (by decide +kernel)
    joinAddress := rfl
    joinValid := (show jumpdestOk code (0x41bb : U256).toNat = true by decide +kernel) }
private def tickMathLadderFactor3 : Bytes := [0xff, 0xe5, 0xca, 0xca, 0x7e, 0x10, 0xe4, 0xe6, 0x1c, 0x36, 0x24, 0xea, 0xa0, 0x94, 0x1c, 0xd0]
private def tickMathLadderCost3 (A : U256) : Nat := 1 + tickMathBitCost A tickMathLadderTest3.mask.toU256 32

private theorem tickMathLadderCostLe3 (A : U256) : tickMathLadderCost3 A ≤ 55 := by
  have h := tickMathBitCost_le A tickMathLadderTest3.mask.toU256 32
  unfold tickMathLadderCost3
  omega

private theorem tickMathLadderStep3
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + tickMathLadderCost3 A ≤ G)
    (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepU A p (tickMathLadderTest3.mask.toU256, tickMathLadderFactor3.toU256) :: S)
      m G (c + tickMathLadderCost3 A) → Reach ⟨0x41bb, ctx, t⟩ P) :
    Reach ⟨0x41b2, ctx, s⟩ P := by
  unfold tickMathLadderCost3 at gas k
  refine h.jumpdest hc (pc := 0x41b2) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ hd => ?_
  refine tickMath_bit_forward tickMathLadderTest3 tickMathLadderTestChecked3 tickMathLadderFactor3.toU256 32
    hc hd (by omega) room ?_ ?_
  · intro u hu productGas kp
    exact tickMath_bit_swap2_forward tickMathLadderProduct3 tickMathLadderProductChecked3
      0x444a tickMathLadderFactor3 (by decide +kernel) (by decide +kernel)
      (GasUnlock.jumpAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (by decide +kernel) rfl hc shifts hu (by omega) room kp
  · intro t ht
    have gasEq : c + 1 + tickMathBitCost A tickMathLadderTest3.mask.toU256 32 =
        c + (1 + tickMathBitCost A tickMathLadderTest3.mask.toU256 32) := by omega
    exact k t (gasEq ▸ ht)

private def tickMathLadderTest4 : TickBitTest :=
  ⟨0x41bc, [0x10], [0x44, 0x2e], 0x442e, 0x41c4⟩
private theorem tickMathLadderTestChecked4 : tickMathLadderTest4.Checked :=
  { maskSize := by decide
    maskNonempty := by decide
    maskOp := GasUnlock.nextAt_trie (pc := 0x41bc) (n := (.push [0x10] (by decide))) (by decide +kernel)
    dupOp := GasUnlock.nextAt_trie (pc := 0x41be) (n := (.plain (.dup 1))) (by decide +kernel)
    andOp := GasUnlock.nextAt_trie (pc := 0x41bf) (n := (.plain .and)) (by decide +kernel)
    targetSize := by decide
    targetNonempty := by decide
    targetOp := GasUnlock.nextAt_trie (pc := 0x41c0) (n := (.push [0x44, 0x2e] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x41c3) (j := .jumpi) (by decide +kernel)
    takenAddress := rfl
    takenValid := (show jumpdestOk code (0x442e : U256).toNat = true by decide +kernel)
    fallAddress := rfl }
private def tickMathLadderProduct4 : TickBitProduct :=
  ⟨0x4441, 1, [0x41, 0xc4], 0x41c4⟩
private theorem tickMathLadderProductChecked4 : tickMathLadderProduct4.Checked :=
  { mulOp := GasUnlock.nextAt_trie (pc := 0x4441) (n := (.plain .mul)) (by decide +kernel)
    shiftPushOp := GasUnlock.nextAt_trie (pc := 0x4442) (n := (.push [0x80] (by decide))) (by decide +kernel)
    shrOp := GasUnlock.nextAt_trie (pc := 0x4444) (n := (.plain .shr)) (by decide +kernel)
    swapOp := GasUnlock.nextAt_trie (pc := 0x4445) (n := (.plain (.swap 1))) (by decide +kernel)
    backSize := by decide
    backNonempty := by decide
    backOp := GasUnlock.nextAt_trie (pc := 0x4446) (n := (.push [0x41, 0xc4] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x4449) (j := .jump) (by decide +kernel)
    joinAddress := rfl
    joinValid := (show jumpdestOk code (0x41c4 : U256).toNat = true by decide +kernel) }
private def tickMathLadderFactor4 : Bytes := [0xff, 0xcb, 0x98, 0x43, 0xd6, 0x0f, 0x61, 0x59, 0xc9, 0xdb, 0x58, 0x83, 0x5c, 0x92, 0x66, 0x44]
private def tickMathLadderCost4 (A : U256) : Nat := 1 + tickMathBitCost A tickMathLadderTest4.mask.toU256 32

private theorem tickMathLadderCostLe4 (A : U256) : tickMathLadderCost4 A ≤ 55 := by
  have h := tickMathBitCost_le A tickMathLadderTest4.mask.toU256 32
  unfold tickMathLadderCost4
  omega

private theorem tickMathLadderStep4
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + tickMathLadderCost4 A ≤ G)
    (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepU A p (tickMathLadderTest4.mask.toU256, tickMathLadderFactor4.toU256) :: S)
      m G (c + tickMathLadderCost4 A) → Reach ⟨0x41c4, ctx, t⟩ P) :
    Reach ⟨0x41bb, ctx, s⟩ P := by
  unfold tickMathLadderCost4 at gas k
  refine h.jumpdest hc (pc := 0x41bb) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ hd => ?_
  refine tickMath_bit_forward tickMathLadderTest4 tickMathLadderTestChecked4 tickMathLadderFactor4.toU256 32
    hc hd (by omega) room ?_ ?_
  · intro u hu productGas kp
    exact tickMath_bit_swap2_forward tickMathLadderProduct4 tickMathLadderProductChecked4
      0x442e tickMathLadderFactor4 (by decide +kernel) (by decide +kernel)
      (GasUnlock.jumpAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (by decide +kernel) rfl hc shifts hu (by omega) room kp
  · intro t ht
    have gasEq : c + 1 + tickMathBitCost A tickMathLadderTest4.mask.toU256 32 =
        c + (1 + tickMathBitCost A tickMathLadderTest4.mask.toU256 32) := by omega
    exact k t (gasEq ▸ ht)

private def tickMathLadderTest5 : TickBitTest :=
  ⟨0x41c5, [0x20], [0x44, 0x12], 0x4412, 0x41cd⟩
private theorem tickMathLadderTestChecked5 : tickMathLadderTest5.Checked :=
  { maskSize := by decide
    maskNonempty := by decide
    maskOp := GasUnlock.nextAt_trie (pc := 0x41c5) (n := (.push [0x20] (by decide))) (by decide +kernel)
    dupOp := GasUnlock.nextAt_trie (pc := 0x41c7) (n := (.plain (.dup 1))) (by decide +kernel)
    andOp := GasUnlock.nextAt_trie (pc := 0x41c8) (n := (.plain .and)) (by decide +kernel)
    targetSize := by decide
    targetNonempty := by decide
    targetOp := GasUnlock.nextAt_trie (pc := 0x41c9) (n := (.push [0x44, 0x12] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x41cc) (j := .jumpi) (by decide +kernel)
    takenAddress := rfl
    takenValid := (show jumpdestOk code (0x4412 : U256).toNat = true by decide +kernel)
    fallAddress := rfl }
private def tickMathLadderProduct5 : TickBitProduct :=
  ⟨0x4425, 1, [0x41, 0xcd], 0x41cd⟩
private theorem tickMathLadderProductChecked5 : tickMathLadderProduct5.Checked :=
  { mulOp := GasUnlock.nextAt_trie (pc := 0x4425) (n := (.plain .mul)) (by decide +kernel)
    shiftPushOp := GasUnlock.nextAt_trie (pc := 0x4426) (n := (.push [0x80] (by decide))) (by decide +kernel)
    shrOp := GasUnlock.nextAt_trie (pc := 0x4428) (n := (.plain .shr)) (by decide +kernel)
    swapOp := GasUnlock.nextAt_trie (pc := 0x4429) (n := (.plain (.swap 1))) (by decide +kernel)
    backSize := by decide
    backNonempty := by decide
    backOp := GasUnlock.nextAt_trie (pc := 0x442a) (n := (.push [0x41, 0xcd] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x442d) (j := .jump) (by decide +kernel)
    joinAddress := rfl
    joinValid := (show jumpdestOk code (0x41cd : U256).toNat = true by decide +kernel) }
private def tickMathLadderFactor5 : Bytes := [0xff, 0x97, 0x3b, 0x41, 0xfa, 0x98, 0xc0, 0x81, 0x47, 0x2e, 0x68, 0x96, 0xdf, 0xb2, 0x54, 0xc0]
private def tickMathLadderCost5 (A : U256) : Nat := 1 + tickMathBitCost A tickMathLadderTest5.mask.toU256 32

private theorem tickMathLadderCostLe5 (A : U256) : tickMathLadderCost5 A ≤ 55 := by
  have h := tickMathBitCost_le A tickMathLadderTest5.mask.toU256 32
  unfold tickMathLadderCost5
  omega

private theorem tickMathLadderStep5
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + tickMathLadderCost5 A ≤ G)
    (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepU A p (tickMathLadderTest5.mask.toU256, tickMathLadderFactor5.toU256) :: S)
      m G (c + tickMathLadderCost5 A) → Reach ⟨0x41cd, ctx, t⟩ P) :
    Reach ⟨0x41c4, ctx, s⟩ P := by
  unfold tickMathLadderCost5 at gas k
  refine h.jumpdest hc (pc := 0x41c4) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ hd => ?_
  refine tickMath_bit_forward tickMathLadderTest5 tickMathLadderTestChecked5 tickMathLadderFactor5.toU256 32
    hc hd (by omega) room ?_ ?_
  · intro u hu productGas kp
    exact tickMath_bit_swap2_forward tickMathLadderProduct5 tickMathLadderProductChecked5
      0x4412 tickMathLadderFactor5 (by decide +kernel) (by decide +kernel)
      (GasUnlock.jumpAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (by decide +kernel) rfl hc shifts hu (by omega) room kp
  · intro t ht
    have gasEq : c + 1 + tickMathBitCost A tickMathLadderTest5.mask.toU256 32 =
        c + (1 + tickMathBitCost A tickMathLadderTest5.mask.toU256 32) := by omega
    exact k t (gasEq ▸ ht)

private def tickMathLadderTest6 : TickBitTest :=
  ⟨0x41ce, [0x40], [0x43, 0xf6], 0x43f6, 0x41d6⟩
private theorem tickMathLadderTestChecked6 : tickMathLadderTest6.Checked :=
  { maskSize := by decide
    maskNonempty := by decide
    maskOp := GasUnlock.nextAt_trie (pc := 0x41ce) (n := (.push [0x40] (by decide))) (by decide +kernel)
    dupOp := GasUnlock.nextAt_trie (pc := 0x41d0) (n := (.plain (.dup 1))) (by decide +kernel)
    andOp := GasUnlock.nextAt_trie (pc := 0x41d1) (n := (.plain .and)) (by decide +kernel)
    targetSize := by decide
    targetNonempty := by decide
    targetOp := GasUnlock.nextAt_trie (pc := 0x41d2) (n := (.push [0x43, 0xf6] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x41d5) (j := .jumpi) (by decide +kernel)
    takenAddress := rfl
    takenValid := (show jumpdestOk code (0x43f6 : U256).toNat = true by decide +kernel)
    fallAddress := rfl }
private def tickMathLadderProduct6 : TickBitProduct :=
  ⟨0x4409, 1, [0x41, 0xd6], 0x41d6⟩
private theorem tickMathLadderProductChecked6 : tickMathLadderProduct6.Checked :=
  { mulOp := GasUnlock.nextAt_trie (pc := 0x4409) (n := (.plain .mul)) (by decide +kernel)
    shiftPushOp := GasUnlock.nextAt_trie (pc := 0x440a) (n := (.push [0x80] (by decide))) (by decide +kernel)
    shrOp := GasUnlock.nextAt_trie (pc := 0x440c) (n := (.plain .shr)) (by decide +kernel)
    swapOp := GasUnlock.nextAt_trie (pc := 0x440d) (n := (.plain (.swap 1))) (by decide +kernel)
    backSize := by decide
    backNonempty := by decide
    backOp := GasUnlock.nextAt_trie (pc := 0x440e) (n := (.push [0x41, 0xd6] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x4411) (j := .jump) (by decide +kernel)
    joinAddress := rfl
    joinValid := (show jumpdestOk code (0x41d6 : U256).toNat = true by decide +kernel) }
private def tickMathLadderFactor6 : Bytes := [0xff, 0x2e, 0xa1, 0x64, 0x66, 0xc9, 0x6a, 0x38, 0x43, 0xec, 0x78, 0xb3, 0x26, 0xb5, 0x28, 0x61]
private def tickMathLadderCost6 (A : U256) : Nat := 1 + tickMathBitCost A tickMathLadderTest6.mask.toU256 32

private theorem tickMathLadderCostLe6 (A : U256) : tickMathLadderCost6 A ≤ 55 := by
  have h := tickMathBitCost_le A tickMathLadderTest6.mask.toU256 32
  unfold tickMathLadderCost6
  omega

private theorem tickMathLadderStep6
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + tickMathLadderCost6 A ≤ G)
    (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepU A p (tickMathLadderTest6.mask.toU256, tickMathLadderFactor6.toU256) :: S)
      m G (c + tickMathLadderCost6 A) → Reach ⟨0x41d6, ctx, t⟩ P) :
    Reach ⟨0x41cd, ctx, s⟩ P := by
  unfold tickMathLadderCost6 at gas k
  refine h.jumpdest hc (pc := 0x41cd) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ hd => ?_
  refine tickMath_bit_forward tickMathLadderTest6 tickMathLadderTestChecked6 tickMathLadderFactor6.toU256 32
    hc hd (by omega) room ?_ ?_
  · intro u hu productGas kp
    exact tickMath_bit_swap2_forward tickMathLadderProduct6 tickMathLadderProductChecked6
      0x43f6 tickMathLadderFactor6 (by decide +kernel) (by decide +kernel)
      (GasUnlock.jumpAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (by decide +kernel) rfl hc shifts hu (by omega) room kp
  · intro t ht
    have gasEq : c + 1 + tickMathBitCost A tickMathLadderTest6.mask.toU256 32 =
        c + (1 + tickMathBitCost A tickMathLadderTest6.mask.toU256 32) := by omega
    exact k t (gasEq ▸ ht)

private def tickMathLadderTest7 : TickBitTest :=
  ⟨0x41d7, [0x80], [0x43, 0xda], 0x43da, 0x41df⟩
private theorem tickMathLadderTestChecked7 : tickMathLadderTest7.Checked :=
  { maskSize := by decide
    maskNonempty := by decide
    maskOp := GasUnlock.nextAt_trie (pc := 0x41d7) (n := (.push [0x80] (by decide))) (by decide +kernel)
    dupOp := GasUnlock.nextAt_trie (pc := 0x41d9) (n := (.plain (.dup 1))) (by decide +kernel)
    andOp := GasUnlock.nextAt_trie (pc := 0x41da) (n := (.plain .and)) (by decide +kernel)
    targetSize := by decide
    targetNonempty := by decide
    targetOp := GasUnlock.nextAt_trie (pc := 0x41db) (n := (.push [0x43, 0xda] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x41de) (j := .jumpi) (by decide +kernel)
    takenAddress := rfl
    takenValid := (show jumpdestOk code (0x43da : U256).toNat = true by decide +kernel)
    fallAddress := rfl }
private def tickMathLadderProduct7 : TickBitProduct :=
  ⟨0x43ed, 1, [0x41, 0xdf], 0x41df⟩
private theorem tickMathLadderProductChecked7 : tickMathLadderProduct7.Checked :=
  { mulOp := GasUnlock.nextAt_trie (pc := 0x43ed) (n := (.plain .mul)) (by decide +kernel)
    shiftPushOp := GasUnlock.nextAt_trie (pc := 0x43ee) (n := (.push [0x80] (by decide))) (by decide +kernel)
    shrOp := GasUnlock.nextAt_trie (pc := 0x43f0) (n := (.plain .shr)) (by decide +kernel)
    swapOp := GasUnlock.nextAt_trie (pc := 0x43f1) (n := (.plain (.swap 1))) (by decide +kernel)
    backSize := by decide
    backNonempty := by decide
    backOp := GasUnlock.nextAt_trie (pc := 0x43f2) (n := (.push [0x41, 0xdf] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x43f5) (j := .jump) (by decide +kernel)
    joinAddress := rfl
    joinValid := (show jumpdestOk code (0x41df : U256).toNat = true by decide +kernel) }
private def tickMathLadderFactor7 : Bytes := [0xfe, 0x5d, 0xee, 0x04, 0x6a, 0x99, 0xa2, 0xa8, 0x11, 0xc4, 0x61, 0xf1, 0x96, 0x9c, 0x30, 0x53]
private def tickMathLadderCost7 (A : U256) : Nat := 1 + tickMathBitCost A tickMathLadderTest7.mask.toU256 32

private theorem tickMathLadderCostLe7 (A : U256) : tickMathLadderCost7 A ≤ 55 := by
  have h := tickMathBitCost_le A tickMathLadderTest7.mask.toU256 32
  unfold tickMathLadderCost7
  omega

private theorem tickMathLadderStep7
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + tickMathLadderCost7 A ≤ G)
    (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepU A p (tickMathLadderTest7.mask.toU256, tickMathLadderFactor7.toU256) :: S)
      m G (c + tickMathLadderCost7 A) → Reach ⟨0x41df, ctx, t⟩ P) :
    Reach ⟨0x41d6, ctx, s⟩ P := by
  unfold tickMathLadderCost7 at gas k
  refine h.jumpdest hc (pc := 0x41d6) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ hd => ?_
  refine tickMath_bit_forward tickMathLadderTest7 tickMathLadderTestChecked7 tickMathLadderFactor7.toU256 32
    hc hd (by omega) room ?_ ?_
  · intro u hu productGas kp
    exact tickMath_bit_swap2_forward tickMathLadderProduct7 tickMathLadderProductChecked7
      0x43da tickMathLadderFactor7 (by decide +kernel) (by decide +kernel)
      (GasUnlock.jumpAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (by decide +kernel) rfl hc shifts hu (by omega) room kp
  · intro t ht
    have gasEq : c + 1 + tickMathBitCost A tickMathLadderTest7.mask.toU256 32 =
        c + (1 + tickMathBitCost A tickMathLadderTest7.mask.toU256 32) := by omega
    exact k t (gasEq ▸ ht)

private def tickMathLadderTest8 : TickBitTest :=
  ⟨0x41e0, [0x01, 0x00], [0x43, 0xbe], 0x43be, 0x41e9⟩
private theorem tickMathLadderTestChecked8 : tickMathLadderTest8.Checked :=
  { maskSize := by decide
    maskNonempty := by decide
    maskOp := GasUnlock.nextAt_trie (pc := 0x41e0) (n := (.push [0x01, 0x00] (by decide))) (by decide +kernel)
    dupOp := GasUnlock.nextAt_trie (pc := 0x41e3) (n := (.plain (.dup 1))) (by decide +kernel)
    andOp := GasUnlock.nextAt_trie (pc := 0x41e4) (n := (.plain .and)) (by decide +kernel)
    targetSize := by decide
    targetNonempty := by decide
    targetOp := GasUnlock.nextAt_trie (pc := 0x41e5) (n := (.push [0x43, 0xbe] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x41e8) (j := .jumpi) (by decide +kernel)
    takenAddress := rfl
    takenValid := (show jumpdestOk code (0x43be : U256).toNat = true by decide +kernel)
    fallAddress := rfl }
private def tickMathLadderProduct8 : TickBitProduct :=
  ⟨0x43d1, 1, [0x41, 0xe9], 0x41e9⟩
private theorem tickMathLadderProductChecked8 : tickMathLadderProduct8.Checked :=
  { mulOp := GasUnlock.nextAt_trie (pc := 0x43d1) (n := (.plain .mul)) (by decide +kernel)
    shiftPushOp := GasUnlock.nextAt_trie (pc := 0x43d2) (n := (.push [0x80] (by decide))) (by decide +kernel)
    shrOp := GasUnlock.nextAt_trie (pc := 0x43d4) (n := (.plain .shr)) (by decide +kernel)
    swapOp := GasUnlock.nextAt_trie (pc := 0x43d5) (n := (.plain (.swap 1))) (by decide +kernel)
    backSize := by decide
    backNonempty := by decide
    backOp := GasUnlock.nextAt_trie (pc := 0x43d6) (n := (.push [0x41, 0xe9] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x43d9) (j := .jump) (by decide +kernel)
    joinAddress := rfl
    joinValid := (show jumpdestOk code (0x41e9 : U256).toNat = true by decide +kernel) }
private def tickMathLadderFactor8 : Bytes := [0xfc, 0xbe, 0x86, 0xc7, 0x90, 0x0a, 0x88, 0xae, 0xdc, 0xff, 0xc8, 0x3b, 0x47, 0x9a, 0xa3, 0xa4]
private def tickMathLadderCost8 (A : U256) : Nat := 1 + tickMathBitCost A tickMathLadderTest8.mask.toU256 32

private theorem tickMathLadderCostLe8 (A : U256) : tickMathLadderCost8 A ≤ 55 := by
  have h := tickMathBitCost_le A tickMathLadderTest8.mask.toU256 32
  unfold tickMathLadderCost8
  omega

private theorem tickMathLadderStep8
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + tickMathLadderCost8 A ≤ G)
    (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepU A p (tickMathLadderTest8.mask.toU256, tickMathLadderFactor8.toU256) :: S)
      m G (c + tickMathLadderCost8 A) → Reach ⟨0x41e9, ctx, t⟩ P) :
    Reach ⟨0x41df, ctx, s⟩ P := by
  unfold tickMathLadderCost8 at gas k
  refine h.jumpdest hc (pc := 0x41df) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ hd => ?_
  refine tickMath_bit_forward tickMathLadderTest8 tickMathLadderTestChecked8 tickMathLadderFactor8.toU256 32
    hc hd (by omega) room ?_ ?_
  · intro u hu productGas kp
    exact tickMath_bit_swap2_forward tickMathLadderProduct8 tickMathLadderProductChecked8
      0x43be tickMathLadderFactor8 (by decide +kernel) (by decide +kernel)
      (GasUnlock.jumpAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (by decide +kernel) rfl hc shifts hu (by omega) room kp
  · intro t ht
    have gasEq : c + 1 + tickMathBitCost A tickMathLadderTest8.mask.toU256 32 =
        c + (1 + tickMathBitCost A tickMathLadderTest8.mask.toU256 32) := by omega
    exact k t (gasEq ▸ ht)

private def tickMathLadderTest9 : TickBitTest :=
  ⟨0x41ea, [0x02, 0x00], [0x43, 0xa2], 0x43a2, 0x41f3⟩
private theorem tickMathLadderTestChecked9 : tickMathLadderTest9.Checked :=
  { maskSize := by decide
    maskNonempty := by decide
    maskOp := GasUnlock.nextAt_trie (pc := 0x41ea) (n := (.push [0x02, 0x00] (by decide))) (by decide +kernel)
    dupOp := GasUnlock.nextAt_trie (pc := 0x41ed) (n := (.plain (.dup 1))) (by decide +kernel)
    andOp := GasUnlock.nextAt_trie (pc := 0x41ee) (n := (.plain .and)) (by decide +kernel)
    targetSize := by decide
    targetNonempty := by decide
    targetOp := GasUnlock.nextAt_trie (pc := 0x41ef) (n := (.push [0x43, 0xa2] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x41f2) (j := .jumpi) (by decide +kernel)
    takenAddress := rfl
    takenValid := (show jumpdestOk code (0x43a2 : U256).toNat = true by decide +kernel)
    fallAddress := rfl }
private def tickMathLadderProduct9 : TickBitProduct :=
  ⟨0x43b5, 1, [0x41, 0xf3], 0x41f3⟩
private theorem tickMathLadderProductChecked9 : tickMathLadderProduct9.Checked :=
  { mulOp := GasUnlock.nextAt_trie (pc := 0x43b5) (n := (.plain .mul)) (by decide +kernel)
    shiftPushOp := GasUnlock.nextAt_trie (pc := 0x43b6) (n := (.push [0x80] (by decide))) (by decide +kernel)
    shrOp := GasUnlock.nextAt_trie (pc := 0x43b8) (n := (.plain .shr)) (by decide +kernel)
    swapOp := GasUnlock.nextAt_trie (pc := 0x43b9) (n := (.plain (.swap 1))) (by decide +kernel)
    backSize := by decide
    backNonempty := by decide
    backOp := GasUnlock.nextAt_trie (pc := 0x43ba) (n := (.push [0x41, 0xf3] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x43bd) (j := .jump) (by decide +kernel)
    joinAddress := rfl
    joinValid := (show jumpdestOk code (0x41f3 : U256).toNat = true by decide +kernel) }
private def tickMathLadderFactor9 : Bytes := [0xf9, 0x87, 0xa7, 0x25, 0x3a, 0xc4, 0x13, 0x17, 0x6f, 0x2b, 0x07, 0x4c, 0xf7, 0x81, 0x5e, 0x54]
private def tickMathLadderCost9 (A : U256) : Nat := 1 + tickMathBitCost A tickMathLadderTest9.mask.toU256 32

private theorem tickMathLadderCostLe9 (A : U256) : tickMathLadderCost9 A ≤ 55 := by
  have h := tickMathBitCost_le A tickMathLadderTest9.mask.toU256 32
  unfold tickMathLadderCost9
  omega

private theorem tickMathLadderStep9
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + tickMathLadderCost9 A ≤ G)
    (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepU A p (tickMathLadderTest9.mask.toU256, tickMathLadderFactor9.toU256) :: S)
      m G (c + tickMathLadderCost9 A) → Reach ⟨0x41f3, ctx, t⟩ P) :
    Reach ⟨0x41e9, ctx, s⟩ P := by
  unfold tickMathLadderCost9 at gas k
  refine h.jumpdest hc (pc := 0x41e9) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ hd => ?_
  refine tickMath_bit_forward tickMathLadderTest9 tickMathLadderTestChecked9 tickMathLadderFactor9.toU256 32
    hc hd (by omega) room ?_ ?_
  · intro u hu productGas kp
    exact tickMath_bit_swap2_forward tickMathLadderProduct9 tickMathLadderProductChecked9
      0x43a2 tickMathLadderFactor9 (by decide +kernel) (by decide +kernel)
      (GasUnlock.jumpAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (by decide +kernel) rfl hc shifts hu (by omega) room kp
  · intro t ht
    have gasEq : c + 1 + tickMathBitCost A tickMathLadderTest9.mask.toU256 32 =
        c + (1 + tickMathBitCost A tickMathLadderTest9.mask.toU256 32) := by omega
    exact k t (gasEq ▸ ht)

private def tickMathLadderTest10 : TickBitTest :=
  ⟨0x41f4, [0x04, 0x00], [0x43, 0x86], 0x4386, 0x41fd⟩
private theorem tickMathLadderTestChecked10 : tickMathLadderTest10.Checked :=
  { maskSize := by decide
    maskNonempty := by decide
    maskOp := GasUnlock.nextAt_trie (pc := 0x41f4) (n := (.push [0x04, 0x00] (by decide))) (by decide +kernel)
    dupOp := GasUnlock.nextAt_trie (pc := 0x41f7) (n := (.plain (.dup 1))) (by decide +kernel)
    andOp := GasUnlock.nextAt_trie (pc := 0x41f8) (n := (.plain .and)) (by decide +kernel)
    targetSize := by decide
    targetNonempty := by decide
    targetOp := GasUnlock.nextAt_trie (pc := 0x41f9) (n := (.push [0x43, 0x86] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x41fc) (j := .jumpi) (by decide +kernel)
    takenAddress := rfl
    takenValid := (show jumpdestOk code (0x4386 : U256).toNat = true by decide +kernel)
    fallAddress := rfl }
private def tickMathLadderProduct10 : TickBitProduct :=
  ⟨0x4399, 1, [0x41, 0xfd], 0x41fd⟩
private theorem tickMathLadderProductChecked10 : tickMathLadderProduct10.Checked :=
  { mulOp := GasUnlock.nextAt_trie (pc := 0x4399) (n := (.plain .mul)) (by decide +kernel)
    shiftPushOp := GasUnlock.nextAt_trie (pc := 0x439a) (n := (.push [0x80] (by decide))) (by decide +kernel)
    shrOp := GasUnlock.nextAt_trie (pc := 0x439c) (n := (.plain .shr)) (by decide +kernel)
    swapOp := GasUnlock.nextAt_trie (pc := 0x439d) (n := (.plain (.swap 1))) (by decide +kernel)
    backSize := by decide
    backNonempty := by decide
    backOp := GasUnlock.nextAt_trie (pc := 0x439e) (n := (.push [0x41, 0xfd] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x43a1) (j := .jump) (by decide +kernel)
    joinAddress := rfl
    joinValid := (show jumpdestOk code (0x41fd : U256).toNat = true by decide +kernel) }
private def tickMathLadderFactor10 : Bytes := [0xf3, 0x39, 0x2b, 0x08, 0x22, 0xb7, 0x00, 0x05, 0x94, 0x0c, 0x7a, 0x39, 0x8e, 0x4b, 0x70, 0xf3]
private def tickMathLadderCost10 (A : U256) : Nat := 1 + tickMathBitCost A tickMathLadderTest10.mask.toU256 32

private theorem tickMathLadderCostLe10 (A : U256) : tickMathLadderCost10 A ≤ 55 := by
  have h := tickMathBitCost_le A tickMathLadderTest10.mask.toU256 32
  unfold tickMathLadderCost10
  omega

private theorem tickMathLadderStep10
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + tickMathLadderCost10 A ≤ G)
    (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepU A p (tickMathLadderTest10.mask.toU256, tickMathLadderFactor10.toU256) :: S)
      m G (c + tickMathLadderCost10 A) → Reach ⟨0x41fd, ctx, t⟩ P) :
    Reach ⟨0x41f3, ctx, s⟩ P := by
  unfold tickMathLadderCost10 at gas k
  refine h.jumpdest hc (pc := 0x41f3) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ hd => ?_
  refine tickMath_bit_forward tickMathLadderTest10 tickMathLadderTestChecked10 tickMathLadderFactor10.toU256 32
    hc hd (by omega) room ?_ ?_
  · intro u hu productGas kp
    exact tickMath_bit_swap2_forward tickMathLadderProduct10 tickMathLadderProductChecked10
      0x4386 tickMathLadderFactor10 (by decide +kernel) (by decide +kernel)
      (GasUnlock.jumpAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (by decide +kernel) rfl hc shifts hu (by omega) room kp
  · intro t ht
    have gasEq : c + 1 + tickMathBitCost A tickMathLadderTest10.mask.toU256 32 =
        c + (1 + tickMathBitCost A tickMathLadderTest10.mask.toU256 32) := by omega
    exact k t (gasEq ▸ ht)

private def tickMathLadderTest11 : TickBitTest :=
  ⟨0x41fe, [0x08, 0x00], [0x43, 0x6a], 0x436a, 0x4207⟩
private theorem tickMathLadderTestChecked11 : tickMathLadderTest11.Checked :=
  { maskSize := by decide
    maskNonempty := by decide
    maskOp := GasUnlock.nextAt_trie (pc := 0x41fe) (n := (.push [0x08, 0x00] (by decide))) (by decide +kernel)
    dupOp := GasUnlock.nextAt_trie (pc := 0x4201) (n := (.plain (.dup 1))) (by decide +kernel)
    andOp := GasUnlock.nextAt_trie (pc := 0x4202) (n := (.plain .and)) (by decide +kernel)
    targetSize := by decide
    targetNonempty := by decide
    targetOp := GasUnlock.nextAt_trie (pc := 0x4203) (n := (.push [0x43, 0x6a] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x4206) (j := .jumpi) (by decide +kernel)
    takenAddress := rfl
    takenValid := (show jumpdestOk code (0x436a : U256).toNat = true by decide +kernel)
    fallAddress := rfl }
private def tickMathLadderProduct11 : TickBitProduct :=
  ⟨0x437d, 1, [0x42, 0x07], 0x4207⟩
private theorem tickMathLadderProductChecked11 : tickMathLadderProduct11.Checked :=
  { mulOp := GasUnlock.nextAt_trie (pc := 0x437d) (n := (.plain .mul)) (by decide +kernel)
    shiftPushOp := GasUnlock.nextAt_trie (pc := 0x437e) (n := (.push [0x80] (by decide))) (by decide +kernel)
    shrOp := GasUnlock.nextAt_trie (pc := 0x4380) (n := (.plain .shr)) (by decide +kernel)
    swapOp := GasUnlock.nextAt_trie (pc := 0x4381) (n := (.plain (.swap 1))) (by decide +kernel)
    backSize := by decide
    backNonempty := by decide
    backOp := GasUnlock.nextAt_trie (pc := 0x4382) (n := (.push [0x42, 0x07] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x4385) (j := .jump) (by decide +kernel)
    joinAddress := rfl
    joinValid := (show jumpdestOk code (0x4207 : U256).toNat = true by decide +kernel) }
private def tickMathLadderFactor11 : Bytes := [0xe7, 0x15, 0x94, 0x75, 0xa2, 0xc2, 0x9b, 0x74, 0x43, 0xb2, 0x9c, 0x7f, 0xa6, 0xe8, 0x89, 0xd9]
private def tickMathLadderCost11 (A : U256) : Nat := 1 + tickMathBitCost A tickMathLadderTest11.mask.toU256 32

private theorem tickMathLadderCostLe11 (A : U256) : tickMathLadderCost11 A ≤ 55 := by
  have h := tickMathBitCost_le A tickMathLadderTest11.mask.toU256 32
  unfold tickMathLadderCost11
  omega

private theorem tickMathLadderStep11
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + tickMathLadderCost11 A ≤ G)
    (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepU A p (tickMathLadderTest11.mask.toU256, tickMathLadderFactor11.toU256) :: S)
      m G (c + tickMathLadderCost11 A) → Reach ⟨0x4207, ctx, t⟩ P) :
    Reach ⟨0x41fd, ctx, s⟩ P := by
  unfold tickMathLadderCost11 at gas k
  refine h.jumpdest hc (pc := 0x41fd) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ hd => ?_
  refine tickMath_bit_forward tickMathLadderTest11 tickMathLadderTestChecked11 tickMathLadderFactor11.toU256 32
    hc hd (by omega) room ?_ ?_
  · intro u hu productGas kp
    exact tickMath_bit_swap2_forward tickMathLadderProduct11 tickMathLadderProductChecked11
      0x436a tickMathLadderFactor11 (by decide +kernel) (by decide +kernel)
      (GasUnlock.jumpAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (by decide +kernel) rfl hc shifts hu (by omega) room kp
  · intro t ht
    have gasEq : c + 1 + tickMathBitCost A tickMathLadderTest11.mask.toU256 32 =
        c + (1 + tickMathBitCost A tickMathLadderTest11.mask.toU256 32) := by omega
    exact k t (gasEq ▸ ht)

private def tickMathLadderTest12 : TickBitTest :=
  ⟨0x4208, [0x10, 0x00], [0x43, 0x4e], 0x434e, 0x4211⟩
private theorem tickMathLadderTestChecked12 : tickMathLadderTest12.Checked :=
  { maskSize := by decide
    maskNonempty := by decide
    maskOp := GasUnlock.nextAt_trie (pc := 0x4208) (n := (.push [0x10, 0x00] (by decide))) (by decide +kernel)
    dupOp := GasUnlock.nextAt_trie (pc := 0x420b) (n := (.plain (.dup 1))) (by decide +kernel)
    andOp := GasUnlock.nextAt_trie (pc := 0x420c) (n := (.plain .and)) (by decide +kernel)
    targetSize := by decide
    targetNonempty := by decide
    targetOp := GasUnlock.nextAt_trie (pc := 0x420d) (n := (.push [0x43, 0x4e] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x4210) (j := .jumpi) (by decide +kernel)
    takenAddress := rfl
    takenValid := (show jumpdestOk code (0x434e : U256).toNat = true by decide +kernel)
    fallAddress := rfl }
private def tickMathLadderProduct12 : TickBitProduct :=
  ⟨0x4361, 1, [0x42, 0x11], 0x4211⟩
private theorem tickMathLadderProductChecked12 : tickMathLadderProduct12.Checked :=
  { mulOp := GasUnlock.nextAt_trie (pc := 0x4361) (n := (.plain .mul)) (by decide +kernel)
    shiftPushOp := GasUnlock.nextAt_trie (pc := 0x4362) (n := (.push [0x80] (by decide))) (by decide +kernel)
    shrOp := GasUnlock.nextAt_trie (pc := 0x4364) (n := (.plain .shr)) (by decide +kernel)
    swapOp := GasUnlock.nextAt_trie (pc := 0x4365) (n := (.plain (.swap 1))) (by decide +kernel)
    backSize := by decide
    backNonempty := by decide
    backOp := GasUnlock.nextAt_trie (pc := 0x4366) (n := (.push [0x42, 0x11] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x4369) (j := .jump) (by decide +kernel)
    joinAddress := rfl
    joinValid := (show jumpdestOk code (0x4211 : U256).toNat = true by decide +kernel) }
private def tickMathLadderFactor12 : Bytes := [0xd0, 0x97, 0xf3, 0xbd, 0xfd, 0x20, 0x22, 0xb8, 0x84, 0x5a, 0xd8, 0xf7, 0x92, 0xaa, 0x58, 0x25]
private def tickMathLadderCost12 (A : U256) : Nat := 1 + tickMathBitCost A tickMathLadderTest12.mask.toU256 32

private theorem tickMathLadderCostLe12 (A : U256) : tickMathLadderCost12 A ≤ 55 := by
  have h := tickMathBitCost_le A tickMathLadderTest12.mask.toU256 32
  unfold tickMathLadderCost12
  omega

private theorem tickMathLadderStep12
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + tickMathLadderCost12 A ≤ G)
    (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepU A p (tickMathLadderTest12.mask.toU256, tickMathLadderFactor12.toU256) :: S)
      m G (c + tickMathLadderCost12 A) → Reach ⟨0x4211, ctx, t⟩ P) :
    Reach ⟨0x4207, ctx, s⟩ P := by
  unfold tickMathLadderCost12 at gas k
  refine h.jumpdest hc (pc := 0x4207) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ hd => ?_
  refine tickMath_bit_forward tickMathLadderTest12 tickMathLadderTestChecked12 tickMathLadderFactor12.toU256 32
    hc hd (by omega) room ?_ ?_
  · intro u hu productGas kp
    exact tickMath_bit_swap2_forward tickMathLadderProduct12 tickMathLadderProductChecked12
      0x434e tickMathLadderFactor12 (by decide +kernel) (by decide +kernel)
      (GasUnlock.jumpAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (by decide +kernel) rfl hc shifts hu (by omega) room kp
  · intro t ht
    have gasEq : c + 1 + tickMathBitCost A tickMathLadderTest12.mask.toU256 32 =
        c + (1 + tickMathBitCost A tickMathLadderTest12.mask.toU256 32) := by omega
    exact k t (gasEq ▸ ht)

private def tickMathLadderTest13 : TickBitTest :=
  ⟨0x4212, [0x20, 0x00], [0x43, 0x32], 0x4332, 0x421b⟩
private theorem tickMathLadderTestChecked13 : tickMathLadderTest13.Checked :=
  { maskSize := by decide
    maskNonempty := by decide
    maskOp := GasUnlock.nextAt_trie (pc := 0x4212) (n := (.push [0x20, 0x00] (by decide))) (by decide +kernel)
    dupOp := GasUnlock.nextAt_trie (pc := 0x4215) (n := (.plain (.dup 1))) (by decide +kernel)
    andOp := GasUnlock.nextAt_trie (pc := 0x4216) (n := (.plain .and)) (by decide +kernel)
    targetSize := by decide
    targetNonempty := by decide
    targetOp := GasUnlock.nextAt_trie (pc := 0x4217) (n := (.push [0x43, 0x32] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x421a) (j := .jumpi) (by decide +kernel)
    takenAddress := rfl
    takenValid := (show jumpdestOk code (0x4332 : U256).toNat = true by decide +kernel)
    fallAddress := rfl }
private def tickMathLadderProduct13 : TickBitProduct :=
  ⟨0x4345, 1, [0x42, 0x1b], 0x421b⟩
private theorem tickMathLadderProductChecked13 : tickMathLadderProduct13.Checked :=
  { mulOp := GasUnlock.nextAt_trie (pc := 0x4345) (n := (.plain .mul)) (by decide +kernel)
    shiftPushOp := GasUnlock.nextAt_trie (pc := 0x4346) (n := (.push [0x80] (by decide))) (by decide +kernel)
    shrOp := GasUnlock.nextAt_trie (pc := 0x4348) (n := (.plain .shr)) (by decide +kernel)
    swapOp := GasUnlock.nextAt_trie (pc := 0x4349) (n := (.plain (.swap 1))) (by decide +kernel)
    backSize := by decide
    backNonempty := by decide
    backOp := GasUnlock.nextAt_trie (pc := 0x434a) (n := (.push [0x42, 0x1b] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x434d) (j := .jump) (by decide +kernel)
    joinAddress := rfl
    joinValid := (show jumpdestOk code (0x421b : U256).toNat = true by decide +kernel) }
private def tickMathLadderFactor13 : Bytes := [0xa9, 0xf7, 0x46, 0x46, 0x2d, 0x87, 0x0f, 0xdf, 0x8a, 0x65, 0xdc, 0x1f, 0x90, 0xe0, 0x61, 0xe5]
private def tickMathLadderCost13 (A : U256) : Nat := 1 + tickMathBitCost A tickMathLadderTest13.mask.toU256 32

private theorem tickMathLadderCostLe13 (A : U256) : tickMathLadderCost13 A ≤ 55 := by
  have h := tickMathBitCost_le A tickMathLadderTest13.mask.toU256 32
  unfold tickMathLadderCost13
  omega

private theorem tickMathLadderStep13
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + tickMathLadderCost13 A ≤ G)
    (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepU A p (tickMathLadderTest13.mask.toU256, tickMathLadderFactor13.toU256) :: S)
      m G (c + tickMathLadderCost13 A) → Reach ⟨0x421b, ctx, t⟩ P) :
    Reach ⟨0x4211, ctx, s⟩ P := by
  unfold tickMathLadderCost13 at gas k
  refine h.jumpdest hc (pc := 0x4211) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ hd => ?_
  refine tickMath_bit_forward tickMathLadderTest13 tickMathLadderTestChecked13 tickMathLadderFactor13.toU256 32
    hc hd (by omega) room ?_ ?_
  · intro u hu productGas kp
    exact tickMath_bit_swap2_forward tickMathLadderProduct13 tickMathLadderProductChecked13
      0x4332 tickMathLadderFactor13 (by decide +kernel) (by decide +kernel)
      (GasUnlock.jumpAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (by decide +kernel) rfl hc shifts hu (by omega) room kp
  · intro t ht
    have gasEq : c + 1 + tickMathBitCost A tickMathLadderTest13.mask.toU256 32 =
        c + (1 + tickMathBitCost A tickMathLadderTest13.mask.toU256 32) := by omega
    exact k t (gasEq ▸ ht)

private def tickMathLadderTest14 : TickBitTest :=
  ⟨0x421c, [0x40, 0x00], [0x43, 0x16], 0x4316, 0x4225⟩
private theorem tickMathLadderTestChecked14 : tickMathLadderTest14.Checked :=
  { maskSize := by decide
    maskNonempty := by decide
    maskOp := GasUnlock.nextAt_trie (pc := 0x421c) (n := (.push [0x40, 0x00] (by decide))) (by decide +kernel)
    dupOp := GasUnlock.nextAt_trie (pc := 0x421f) (n := (.plain (.dup 1))) (by decide +kernel)
    andOp := GasUnlock.nextAt_trie (pc := 0x4220) (n := (.plain .and)) (by decide +kernel)
    targetSize := by decide
    targetNonempty := by decide
    targetOp := GasUnlock.nextAt_trie (pc := 0x4221) (n := (.push [0x43, 0x16] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x4224) (j := .jumpi) (by decide +kernel)
    takenAddress := rfl
    takenValid := (show jumpdestOk code (0x4316 : U256).toNat = true by decide +kernel)
    fallAddress := rfl }
private def tickMathLadderProduct14 : TickBitProduct :=
  ⟨0x4329, 1, [0x42, 0x25], 0x4225⟩
private theorem tickMathLadderProductChecked14 : tickMathLadderProduct14.Checked :=
  { mulOp := GasUnlock.nextAt_trie (pc := 0x4329) (n := (.plain .mul)) (by decide +kernel)
    shiftPushOp := GasUnlock.nextAt_trie (pc := 0x432a) (n := (.push [0x80] (by decide))) (by decide +kernel)
    shrOp := GasUnlock.nextAt_trie (pc := 0x432c) (n := (.plain .shr)) (by decide +kernel)
    swapOp := GasUnlock.nextAt_trie (pc := 0x432d) (n := (.plain (.swap 1))) (by decide +kernel)
    backSize := by decide
    backNonempty := by decide
    backOp := GasUnlock.nextAt_trie (pc := 0x432e) (n := (.push [0x42, 0x25] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x4331) (j := .jump) (by decide +kernel)
    joinAddress := rfl
    joinValid := (show jumpdestOk code (0x4225 : U256).toNat = true by decide +kernel) }
private def tickMathLadderFactor14 : Bytes := [0x70, 0xd8, 0x69, 0xa1, 0x56, 0xd2, 0xa1, 0xb8, 0x90, 0xbb, 0x3d, 0xf6, 0x2b, 0xaf, 0x32, 0xf7]
private def tickMathLadderCost14 (A : U256) : Nat := 1 + tickMathBitCost A tickMathLadderTest14.mask.toU256 32

private theorem tickMathLadderCostLe14 (A : U256) : tickMathLadderCost14 A ≤ 55 := by
  have h := tickMathBitCost_le A tickMathLadderTest14.mask.toU256 32
  unfold tickMathLadderCost14
  omega

private theorem tickMathLadderStep14
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + tickMathLadderCost14 A ≤ G)
    (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepU A p (tickMathLadderTest14.mask.toU256, tickMathLadderFactor14.toU256) :: S)
      m G (c + tickMathLadderCost14 A) → Reach ⟨0x4225, ctx, t⟩ P) :
    Reach ⟨0x421b, ctx, s⟩ P := by
  unfold tickMathLadderCost14 at gas k
  refine h.jumpdest hc (pc := 0x421b) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ hd => ?_
  refine tickMath_bit_forward tickMathLadderTest14 tickMathLadderTestChecked14 tickMathLadderFactor14.toU256 32
    hc hd (by omega) room ?_ ?_
  · intro u hu productGas kp
    exact tickMath_bit_swap2_forward tickMathLadderProduct14 tickMathLadderProductChecked14
      0x4316 tickMathLadderFactor14 (by decide +kernel) (by decide +kernel)
      (GasUnlock.jumpAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (by decide +kernel) rfl hc shifts hu (by omega) room kp
  · intro t ht
    have gasEq : c + 1 + tickMathBitCost A tickMathLadderTest14.mask.toU256 32 =
        c + (1 + tickMathBitCost A tickMathLadderTest14.mask.toU256 32) := by omega
    exact k t (gasEq ▸ ht)

private def tickMathLadderTest15 : TickBitTest :=
  ⟨0x4226, [0x80, 0x00], [0x42, 0xfa], 0x42fa, 0x422f⟩
private theorem tickMathLadderTestChecked15 : tickMathLadderTest15.Checked :=
  { maskSize := by decide
    maskNonempty := by decide
    maskOp := GasUnlock.nextAt_trie (pc := 0x4226) (n := (.push [0x80, 0x00] (by decide))) (by decide +kernel)
    dupOp := GasUnlock.nextAt_trie (pc := 0x4229) (n := (.plain (.dup 1))) (by decide +kernel)
    andOp := GasUnlock.nextAt_trie (pc := 0x422a) (n := (.plain .and)) (by decide +kernel)
    targetSize := by decide
    targetNonempty := by decide
    targetOp := GasUnlock.nextAt_trie (pc := 0x422b) (n := (.push [0x42, 0xfa] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x422e) (j := .jumpi) (by decide +kernel)
    takenAddress := rfl
    takenValid := (show jumpdestOk code (0x42fa : U256).toNat = true by decide +kernel)
    fallAddress := rfl }
private def tickMathLadderProduct15 : TickBitProduct :=
  ⟨0x430d, 1, [0x42, 0x2f], 0x422f⟩
private theorem tickMathLadderProductChecked15 : tickMathLadderProduct15.Checked :=
  { mulOp := GasUnlock.nextAt_trie (pc := 0x430d) (n := (.plain .mul)) (by decide +kernel)
    shiftPushOp := GasUnlock.nextAt_trie (pc := 0x430e) (n := (.push [0x80] (by decide))) (by decide +kernel)
    shrOp := GasUnlock.nextAt_trie (pc := 0x4310) (n := (.plain .shr)) (by decide +kernel)
    swapOp := GasUnlock.nextAt_trie (pc := 0x4311) (n := (.plain (.swap 1))) (by decide +kernel)
    backSize := by decide
    backNonempty := by decide
    backOp := GasUnlock.nextAt_trie (pc := 0x4312) (n := (.push [0x42, 0x2f] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x4315) (j := .jump) (by decide +kernel)
    joinAddress := rfl
    joinValid := (show jumpdestOk code (0x422f : U256).toNat = true by decide +kernel) }
private def tickMathLadderFactor15 : Bytes := [0x31, 0xbe, 0x13, 0x5f, 0x97, 0xd0, 0x8f, 0xd9, 0x81, 0x23, 0x15, 0x05, 0x54, 0x2f, 0xcf, 0xa6]
private def tickMathLadderCost15 (A : U256) : Nat := 1 + tickMathBitCost A tickMathLadderTest15.mask.toU256 32

private theorem tickMathLadderCostLe15 (A : U256) : tickMathLadderCost15 A ≤ 55 := by
  have h := tickMathBitCost_le A tickMathLadderTest15.mask.toU256 32
  unfold tickMathLadderCost15
  omega

private theorem tickMathLadderStep15
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + tickMathLadderCost15 A ≤ G)
    (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepU A p (tickMathLadderTest15.mask.toU256, tickMathLadderFactor15.toU256) :: S)
      m G (c + tickMathLadderCost15 A) → Reach ⟨0x422f, ctx, t⟩ P) :
    Reach ⟨0x4225, ctx, s⟩ P := by
  unfold tickMathLadderCost15 at gas k
  refine h.jumpdest hc (pc := 0x4225) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ hd => ?_
  refine tickMath_bit_forward tickMathLadderTest15 tickMathLadderTestChecked15 tickMathLadderFactor15.toU256 32
    hc hd (by omega) room ?_ ?_
  · intro u hu productGas kp
    exact tickMath_bit_swap2_forward tickMathLadderProduct15 tickMathLadderProductChecked15
      0x42fa tickMathLadderFactor15 (by decide +kernel) (by decide +kernel)
      (GasUnlock.jumpAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (by decide +kernel) rfl hc shifts hu (by omega) room kp
  · intro t ht
    have gasEq : c + 1 + tickMathBitCost A tickMathLadderTest15.mask.toU256 32 =
        c + (1 + tickMathBitCost A tickMathLadderTest15.mask.toU256 32) := by omega
    exact k t (gasEq ▸ ht)

private def tickMathLadderTest16 : TickBitTest :=
  ⟨0x4230, [0x01, 0x00, 0x00], [0x42, 0xde], 0x42de, 0x423a⟩
private theorem tickMathLadderTestChecked16 : tickMathLadderTest16.Checked :=
  { maskSize := by decide
    maskNonempty := by decide
    maskOp := GasUnlock.nextAt_trie (pc := 0x4230) (n := (.push [0x01, 0x00, 0x00] (by decide))) (by decide +kernel)
    dupOp := GasUnlock.nextAt_trie (pc := 0x4234) (n := (.plain (.dup 1))) (by decide +kernel)
    andOp := GasUnlock.nextAt_trie (pc := 0x4235) (n := (.plain .and)) (by decide +kernel)
    targetSize := by decide
    targetNonempty := by decide
    targetOp := GasUnlock.nextAt_trie (pc := 0x4236) (n := (.push [0x42, 0xde] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x4239) (j := .jumpi) (by decide +kernel)
    takenAddress := rfl
    takenValid := (show jumpdestOk code (0x42de : U256).toNat = true by decide +kernel)
    fallAddress := rfl }
private def tickMathLadderProduct16 : TickBitProduct :=
  ⟨0x42f1, 1, [0x42, 0x3a], 0x423a⟩
private theorem tickMathLadderProductChecked16 : tickMathLadderProduct16.Checked :=
  { mulOp := GasUnlock.nextAt_trie (pc := 0x42f1) (n := (.plain .mul)) (by decide +kernel)
    shiftPushOp := GasUnlock.nextAt_trie (pc := 0x42f2) (n := (.push [0x80] (by decide))) (by decide +kernel)
    shrOp := GasUnlock.nextAt_trie (pc := 0x42f4) (n := (.plain .shr)) (by decide +kernel)
    swapOp := GasUnlock.nextAt_trie (pc := 0x42f5) (n := (.plain (.swap 1))) (by decide +kernel)
    backSize := by decide
    backNonempty := by decide
    backOp := GasUnlock.nextAt_trie (pc := 0x42f6) (n := (.push [0x42, 0x3a] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x42f9) (j := .jump) (by decide +kernel)
    joinAddress := rfl
    joinValid := (show jumpdestOk code (0x423a : U256).toNat = true by decide +kernel) }
private def tickMathLadderFactor16 : Bytes := [0x09, 0xaa, 0x50, 0x8b, 0x5b, 0x7a, 0x84, 0xe1, 0xc6, 0x77, 0xde, 0x54, 0xf3, 0xe9, 0x9b, 0xc9]
private def tickMathLadderCost16 (A : U256) : Nat := 1 + tickMathBitCost A tickMathLadderTest16.mask.toU256 32

private theorem tickMathLadderCostLe16 (A : U256) : tickMathLadderCost16 A ≤ 55 := by
  have h := tickMathBitCost_le A tickMathLadderTest16.mask.toU256 32
  unfold tickMathLadderCost16
  omega

private theorem tickMathLadderStep16
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + tickMathLadderCost16 A ≤ G)
    (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepU A p (tickMathLadderTest16.mask.toU256, tickMathLadderFactor16.toU256) :: S)
      m G (c + tickMathLadderCost16 A) → Reach ⟨0x423a, ctx, t⟩ P) :
    Reach ⟨0x422f, ctx, s⟩ P := by
  unfold tickMathLadderCost16 at gas k
  refine h.jumpdest hc (pc := 0x422f) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ hd => ?_
  refine tickMath_bit_forward tickMathLadderTest16 tickMathLadderTestChecked16 tickMathLadderFactor16.toU256 32
    hc hd (by omega) room ?_ ?_
  · intro u hu productGas kp
    exact tickMath_bit_swap2_forward tickMathLadderProduct16 tickMathLadderProductChecked16
      0x42de tickMathLadderFactor16 (by decide +kernel) (by decide +kernel)
      (GasUnlock.jumpAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (by decide +kernel) rfl hc shifts hu (by omega) room kp
  · intro t ht
    have gasEq : c + 1 + tickMathBitCost A tickMathLadderTest16.mask.toU256 32 =
        c + (1 + tickMathBitCost A tickMathLadderTest16.mask.toU256 32) := by omega
    exact k t (gasEq ▸ ht)

private def tickMathLadderTest17 : TickBitTest :=
  ⟨0x423b, [0x02, 0x00, 0x00], [0x42, 0xc3], 0x42c3, 0x4245⟩
private theorem tickMathLadderTestChecked17 : tickMathLadderTest17.Checked :=
  { maskSize := by decide
    maskNonempty := by decide
    maskOp := GasUnlock.nextAt_trie (pc := 0x423b) (n := (.push [0x02, 0x00, 0x00] (by decide))) (by decide +kernel)
    dupOp := GasUnlock.nextAt_trie (pc := 0x423f) (n := (.plain (.dup 1))) (by decide +kernel)
    andOp := GasUnlock.nextAt_trie (pc := 0x4240) (n := (.plain .and)) (by decide +kernel)
    targetSize := by decide
    targetNonempty := by decide
    targetOp := GasUnlock.nextAt_trie (pc := 0x4241) (n := (.push [0x42, 0xc3] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x4244) (j := .jumpi) (by decide +kernel)
    takenAddress := rfl
    takenValid := (show jumpdestOk code (0x42c3 : U256).toNat = true by decide +kernel)
    fallAddress := rfl }
private def tickMathLadderProduct17 : TickBitProduct :=
  ⟨0x42d5, 1, [0x42, 0x45], 0x4245⟩
private theorem tickMathLadderProductChecked17 : tickMathLadderProduct17.Checked :=
  { mulOp := GasUnlock.nextAt_trie (pc := 0x42d5) (n := (.plain .mul)) (by decide +kernel)
    shiftPushOp := GasUnlock.nextAt_trie (pc := 0x42d6) (n := (.push [0x80] (by decide))) (by decide +kernel)
    shrOp := GasUnlock.nextAt_trie (pc := 0x42d8) (n := (.plain .shr)) (by decide +kernel)
    swapOp := GasUnlock.nextAt_trie (pc := 0x42d9) (n := (.plain (.swap 1))) (by decide +kernel)
    backSize := by decide
    backNonempty := by decide
    backOp := GasUnlock.nextAt_trie (pc := 0x42da) (n := (.push [0x42, 0x45] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x42dd) (j := .jump) (by decide +kernel)
    joinAddress := rfl
    joinValid := (show jumpdestOk code (0x4245 : U256).toNat = true by decide +kernel) }
private def tickMathLadderFactor17 : Bytes := [0x5d, 0x6a, 0xf8, 0xde, 0xdb, 0x81, 0x19, 0x66, 0x99, 0xc3, 0x29, 0x22, 0x5e, 0xe6, 0x04]
private def tickMathLadderCost17 (A : U256) : Nat := 1 + tickMathBitCost A tickMathLadderTest17.mask.toU256 32

private theorem tickMathLadderCostLe17 (A : U256) : tickMathLadderCost17 A ≤ 55 := by
  have h := tickMathBitCost_le A tickMathLadderTest17.mask.toU256 32
  unfold tickMathLadderCost17
  omega

private theorem tickMathLadderStep17
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + tickMathLadderCost17 A ≤ G)
    (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepU A p (tickMathLadderTest17.mask.toU256, tickMathLadderFactor17.toU256) :: S)
      m G (c + tickMathLadderCost17 A) → Reach ⟨0x4245, ctx, t⟩ P) :
    Reach ⟨0x423a, ctx, s⟩ P := by
  unfold tickMathLadderCost17 at gas k
  refine h.jumpdest hc (pc := 0x423a) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ hd => ?_
  refine tickMath_bit_forward tickMathLadderTest17 tickMathLadderTestChecked17 tickMathLadderFactor17.toU256 32
    hc hd (by omega) room ?_ ?_
  · intro u hu productGas kp
    exact tickMath_bit_swap2_forward tickMathLadderProduct17 tickMathLadderProductChecked17
      0x42c3 tickMathLadderFactor17 (by decide +kernel) (by decide +kernel)
      (GasUnlock.jumpAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (by decide +kernel) rfl hc shifts hu (by omega) room kp
  · intro t ht
    have gasEq : c + 1 + tickMathBitCost A tickMathLadderTest17.mask.toU256 32 =
        c + (1 + tickMathBitCost A tickMathLadderTest17.mask.toU256 32) := by omega
    exact k t (gasEq ▸ ht)

private def tickMathLadderTest18 : TickBitTest :=
  ⟨0x4246, [0x04, 0x00, 0x00], [0x42, 0xa8], 0x42a8, 0x4250⟩
private theorem tickMathLadderTestChecked18 : tickMathLadderTest18.Checked :=
  { maskSize := by decide
    maskNonempty := by decide
    maskOp := GasUnlock.nextAt_trie (pc := 0x4246) (n := (.push [0x04, 0x00, 0x00] (by decide))) (by decide +kernel)
    dupOp := GasUnlock.nextAt_trie (pc := 0x424a) (n := (.plain (.dup 1))) (by decide +kernel)
    andOp := GasUnlock.nextAt_trie (pc := 0x424b) (n := (.plain .and)) (by decide +kernel)
    targetSize := by decide
    targetNonempty := by decide
    targetOp := GasUnlock.nextAt_trie (pc := 0x424c) (n := (.push [0x42, 0xa8] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x424f) (j := .jumpi) (by decide +kernel)
    takenAddress := rfl
    takenValid := (show jumpdestOk code (0x42a8 : U256).toNat = true by decide +kernel)
    fallAddress := rfl }
private def tickMathLadderProduct18 : TickBitProduct :=
  ⟨0x42ba, 1, [0x42, 0x50], 0x4250⟩
private theorem tickMathLadderProductChecked18 : tickMathLadderProduct18.Checked :=
  { mulOp := GasUnlock.nextAt_trie (pc := 0x42ba) (n := (.plain .mul)) (by decide +kernel)
    shiftPushOp := GasUnlock.nextAt_trie (pc := 0x42bb) (n := (.push [0x80] (by decide))) (by decide +kernel)
    shrOp := GasUnlock.nextAt_trie (pc := 0x42bd) (n := (.plain .shr)) (by decide +kernel)
    swapOp := GasUnlock.nextAt_trie (pc := 0x42be) (n := (.plain (.swap 1))) (by decide +kernel)
    backSize := by decide
    backNonempty := by decide
    backOp := GasUnlock.nextAt_trie (pc := 0x42bf) (n := (.push [0x42, 0x50] (by decide))) (by decide +kernel)
    jumpOp := GasUnlock.jumpAt_trie (pc := 0x42c2) (j := .jump) (by decide +kernel)
    joinAddress := rfl
    joinValid := (show jumpdestOk code (0x4250 : U256).toNat = true by decide +kernel) }
private def tickMathLadderFactor18 : Bytes := [0x22, 0x16, 0xe5, 0x84, 0xf5, 0xfa, 0x1e, 0xa9, 0x26, 0x04, 0x1b, 0xed, 0xfe, 0x98]
private def tickMathLadderCost18 (A : U256) : Nat := 1 + tickMathBitCost A tickMathLadderTest18.mask.toU256 35

private theorem tickMathLadderCostLe18 (A : U256) : tickMathLadderCost18 A ≤ 58 := by
  have h := tickMathBitCost_le A tickMathLadderTest18.mask.toU256 35
  unfold tickMathLadderCost18
  omega

private theorem tickMathLadderStep18
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + tickMathLadderCost18 A ≤ G)
    (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepU A p (tickMathLadderTest18.mask.toU256, tickMathLadderFactor18.toU256) :: S)
      m G (c + tickMathLadderCost18 A) → Reach ⟨0x4250, ctx, t⟩ P) :
    Reach ⟨0x4245, ctx, s⟩ P := by
  unfold tickMathLadderCost18 at gas k
  refine h.jumpdest hc (pc := 0x4245) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ hd => ?_
  refine tickMath_bit_forward tickMathLadderTest18 tickMathLadderTestChecked18 tickMathLadderFactor18.toU256 35
    hc hd (by omega) room ?_ ?_
  · intro u hu productGas kp
    exact tickMath_bit_swap1_swap3_forward tickMathLadderProduct18 tickMathLadderProductChecked18
      0x42a8 tickMathLadderFactor18 (by decide +kernel) (by decide +kernel)
      (GasUnlock.jumpAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (GasUnlock.nextAt_trie (by decide +kernel))
      (by decide +kernel) rfl hc shifts hu (by omega) room kp
  · intro t ht
    have gasEq : c + 1 + tickMathBitCost A tickMathLadderTest18.mask.toU256 35 =
        c + (1 + tickMathBitCost A tickMathLadderTest18.mask.toU256 35) := by omega
    exact k t (gasEq ▸ ht)

private def tickMathPairs1To6 : List (U256 × U256) := [
  (tickMathLadderTest1.mask.toU256, tickMathLadderFactor1.toU256),
  (tickMathLadderTest2.mask.toU256, tickMathLadderFactor2.toU256),
  (tickMathLadderTest3.mask.toU256, tickMathLadderFactor3.toU256),
  (tickMathLadderTest4.mask.toU256, tickMathLadderFactor4.toU256),
  (tickMathLadderTest5.mask.toU256, tickMathLadderFactor5.toU256),
  (tickMathLadderTest6.mask.toU256, tickMathLadderFactor6.toU256)]

private def tickMathGas1To6 (A : U256) : Nat :=
  tickMathLadderCost1 A +
  tickMathLadderCost2 A +
  tickMathLadderCost3 A +
  tickMathLadderCost4 A +
  tickMathLadderCost5 A +
  tickMathLadderCost6 A

private theorem tickMathGas1To6_le (A : U256) : tickMathGas1To6 A ≤ 329 := by
  unfold tickMathGas1To6
  have bound1 := tickMathLadderCostLe1 A
  have bound2 := tickMathLadderCostLe2 A
  have bound3 := tickMathLadderCostLe3 A
  have bound4 := tickMathLadderCostLe4 A
  have bound5 := tickMathLadderCostLe5 A
  have bound6 := tickMathLadderCostLe6 A
  omega

private theorem tickMath_ladder_1_to_6
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + 329 ≤ G) (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepsU A tickMathPairs1To6 p :: S)
      m G (c + tickMathGas1To6 A) → Reach ⟨0x41d6, ctx, t⟩ P) :
    Reach ⟨0x41a1, ctx, s⟩ P := by
  have bound1 := tickMathLadderCostLe1 A
  refine tickMathLadderStep1 hc shifts h (by omega) room fun _ h1 => ?_
  let spent1 := c + tickMathLadderCost1 A
  have available1 : spent1 + 275 ≤ G := by dsimp only [spent1]; omega
  change Sh W _ _ m G spent1 at h1
  have bound2 := tickMathLadderCostLe2 A
  refine tickMathLadderStep2 hc shifts h1 (by omega) room fun _ h2 => ?_
  let spent2 := spent1 + tickMathLadderCost2 A
  have available2 : spent2 + 220 ≤ G := by dsimp only [spent2]; omega
  change Sh W _ _ m G spent2 at h2
  have bound3 := tickMathLadderCostLe3 A
  refine tickMathLadderStep3 hc shifts h2 (by omega) room fun _ h3 => ?_
  let spent3 := spent2 + tickMathLadderCost3 A
  have available3 : spent3 + 165 ≤ G := by dsimp only [spent3]; omega
  change Sh W _ _ m G spent3 at h3
  have bound4 := tickMathLadderCostLe4 A
  refine tickMathLadderStep4 hc shifts h3 (by omega) room fun _ h4 => ?_
  let spent4 := spent3 + tickMathLadderCost4 A
  have available4 : spent4 + 110 ≤ G := by dsimp only [spent4]; omega
  change Sh W _ _ m G spent4 at h4
  have bound5 := tickMathLadderCostLe5 A
  refine tickMathLadderStep5 hc shifts h4 (by omega) room fun _ h5 => ?_
  let spent5 := spent4 + tickMathLadderCost5 A
  have available5 : spent5 + 55 ≤ G := by dsimp only [spent5]; omega
  change Sh W _ _ m G spent5 at h5
  have bound6 := tickMathLadderCostLe6 A
  refine tickMathLadderStep6 hc shifts h5 (by omega) room fun t ht => k t ?_
  have charge : spent5 + tickMathLadderCost6 A = c + tickMathGas1To6 A := by
    simp only [tickMathGas1To6, spent1, spent2, spent3, spent4, spent5]
    omega
  simpa only [fwdStepsU, tickMathPairs1To6, List.foldl] using (charge ▸ ht)

private def tickMathPairs7To12 : List (U256 × U256) := [
  (tickMathLadderTest7.mask.toU256, tickMathLadderFactor7.toU256),
  (tickMathLadderTest8.mask.toU256, tickMathLadderFactor8.toU256),
  (tickMathLadderTest9.mask.toU256, tickMathLadderFactor9.toU256),
  (tickMathLadderTest10.mask.toU256, tickMathLadderFactor10.toU256),
  (tickMathLadderTest11.mask.toU256, tickMathLadderFactor11.toU256),
  (tickMathLadderTest12.mask.toU256, tickMathLadderFactor12.toU256)]

private def tickMathGas7To12 (A : U256) : Nat :=
  tickMathLadderCost7 A +
  tickMathLadderCost8 A +
  tickMathLadderCost9 A +
  tickMathLadderCost10 A +
  tickMathLadderCost11 A +
  tickMathLadderCost12 A

private theorem tickMathGas7To12_le (A : U256) : tickMathGas7To12 A ≤ 330 := by
  unfold tickMathGas7To12
  have bound7 := tickMathLadderCostLe7 A
  have bound8 := tickMathLadderCostLe8 A
  have bound9 := tickMathLadderCostLe9 A
  have bound10 := tickMathLadderCostLe10 A
  have bound11 := tickMathLadderCostLe11 A
  have bound12 := tickMathLadderCostLe12 A
  omega

private theorem tickMath_ladder_7_to_12
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + 330 ≤ G) (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepsU A tickMathPairs7To12 p :: S)
      m G (c + tickMathGas7To12 A) → Reach ⟨0x4211, ctx, t⟩ P) :
    Reach ⟨0x41d6, ctx, s⟩ P := by
  have bound7 := tickMathLadderCostLe7 A
  refine tickMathLadderStep7 hc shifts h (by omega) room fun _ h7 => ?_
  let spent7 := c + tickMathLadderCost7 A
  have available7 : spent7 + 275 ≤ G := by dsimp only [spent7]; omega
  change Sh W _ _ m G spent7 at h7
  have bound8 := tickMathLadderCostLe8 A
  refine tickMathLadderStep8 hc shifts h7 (by omega) room fun _ h8 => ?_
  let spent8 := spent7 + tickMathLadderCost8 A
  have available8 : spent8 + 220 ≤ G := by dsimp only [spent8]; omega
  change Sh W _ _ m G spent8 at h8
  have bound9 := tickMathLadderCostLe9 A
  refine tickMathLadderStep9 hc shifts h8 (by omega) room fun _ h9 => ?_
  let spent9 := spent8 + tickMathLadderCost9 A
  have available9 : spent9 + 165 ≤ G := by dsimp only [spent9]; omega
  change Sh W _ _ m G spent9 at h9
  have bound10 := tickMathLadderCostLe10 A
  refine tickMathLadderStep10 hc shifts h9 (by omega) room fun _ h10 => ?_
  let spent10 := spent9 + tickMathLadderCost10 A
  have available10 : spent10 + 110 ≤ G := by dsimp only [spent10]; omega
  change Sh W _ _ m G spent10 at h10
  have bound11 := tickMathLadderCostLe11 A
  refine tickMathLadderStep11 hc shifts h10 (by omega) room fun _ h11 => ?_
  let spent11 := spent10 + tickMathLadderCost11 A
  have available11 : spent11 + 55 ≤ G := by dsimp only [spent11]; omega
  change Sh W _ _ m G spent11 at h11
  have bound12 := tickMathLadderCostLe12 A
  refine tickMathLadderStep12 hc shifts h11 (by omega) room fun t ht => k t ?_
  have charge : spent11 + tickMathLadderCost12 A = c + tickMathGas7To12 A := by
    simp only [tickMathGas7To12, spent7, spent8, spent9, spent10, spent11]
    omega
  simpa only [fwdStepsU, tickMathPairs7To12, List.foldl] using (charge ▸ ht)

private def tickMathPairs13To18 : List (U256 × U256) := [
  (tickMathLadderTest13.mask.toU256, tickMathLadderFactor13.toU256),
  (tickMathLadderTest14.mask.toU256, tickMathLadderFactor14.toU256),
  (tickMathLadderTest15.mask.toU256, tickMathLadderFactor15.toU256),
  (tickMathLadderTest16.mask.toU256, tickMathLadderFactor16.toU256),
  (tickMathLadderTest17.mask.toU256, tickMathLadderFactor17.toU256),
  (tickMathLadderTest18.mask.toU256, tickMathLadderFactor18.toU256)]

private def tickMathGas13To18 (A : U256) : Nat :=
  tickMathLadderCost13 A +
  tickMathLadderCost14 A +
  tickMathLadderCost15 A +
  tickMathLadderCost16 A +
  tickMathLadderCost17 A +
  tickMathLadderCost18 A

private theorem tickMathGas13To18_le (A : U256) : tickMathGas13To18 A ≤ 333 := by
  unfold tickMathGas13To18
  have bound13 := tickMathLadderCostLe13 A
  have bound14 := tickMathLadderCostLe14 A
  have bound15 := tickMathLadderCostLe15 A
  have bound16 := tickMathLadderCostLe16 A
  have bound17 := tickMathLadderCostLe17 A
  have bound18 := tickMathLadderCostLe18 A
  omega

private theorem tickMath_ladder_13_to_18
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + 333 ≤ G) (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (A :: T :: fwdStepsU A tickMathPairs13To18 p :: S)
      m G (c + tickMathGas13To18 A) → Reach ⟨0x4250, ctx, t⟩ P) :
    Reach ⟨0x4211, ctx, s⟩ P := by
  have bound13 := tickMathLadderCostLe13 A
  refine tickMathLadderStep13 hc shifts h (by omega) room fun _ h13 => ?_
  let spent13 := c + tickMathLadderCost13 A
  have available13 : spent13 + 278 ≤ G := by dsimp only [spent13]; omega
  change Sh W _ _ m G spent13 at h13
  have bound14 := tickMathLadderCostLe14 A
  refine tickMathLadderStep14 hc shifts h13 (by omega) room fun _ h14 => ?_
  let spent14 := spent13 + tickMathLadderCost14 A
  have available14 : spent14 + 223 ≤ G := by dsimp only [spent14]; omega
  change Sh W _ _ m G spent14 at h14
  have bound15 := tickMathLadderCostLe15 A
  refine tickMathLadderStep15 hc shifts h14 (by omega) room fun _ h15 => ?_
  let spent15 := spent14 + tickMathLadderCost15 A
  have available15 : spent15 + 168 ≤ G := by dsimp only [spent15]; omega
  change Sh W _ _ m G spent15 at h15
  have bound16 := tickMathLadderCostLe16 A
  refine tickMathLadderStep16 hc shifts h15 (by omega) room fun _ h16 => ?_
  let spent16 := spent15 + tickMathLadderCost16 A
  have available16 : spent16 + 113 ≤ G := by dsimp only [spent16]; omega
  change Sh W _ _ m G spent16 at h16
  have bound17 := tickMathLadderCostLe17 A
  refine tickMathLadderStep17 hc shifts h16 (by omega) room fun _ h17 => ?_
  let spent17 := spent16 + tickMathLadderCost17 A
  have available17 : spent17 + 58 ≤ G := by dsimp only [spent17]; omega
  change Sh W _ _ m G spent17 at h17
  have bound18 := tickMathLadderCostLe18 A
  refine tickMathLadderStep18 hc shifts h17 (by omega) room fun t ht => k t ?_
  have charge : spent17 + tickMathLadderCost18 A = c + tickMathGas13To18 A := by
    simp only [tickMathGas13To18, spent13, spent14, spent15, spent16, spent17]
    omega
  simpa only [fwdStepsU, tickMathPairs13To18, List.foldl] using (charge ▸ ht)

private theorem tickMathLadderPairs :
    ladderPairs Blanc.CL.TickMath.tickConsts.tail 1 =
      tickMathPairs1To6 ++ tickMathPairs7To12 ++ tickMathPairs13To18 ++ [(Bytes.toU256 [0x08, 0x00, 0x00], Bytes.toU256 [0x04, 0x8a, 0x17, 0x03, 0x91, 0xf7, 0xdc, 0x42, 0x44, 0x4e, 0x8f, 0xa2])] := by
  decide +kernel

/-- Exact nominal gas from the first mask PUSH to the inversion entry. -/
def tickMathLadderGas (A : U256) : Nat :=
  tickMathGas1To6 A + tickMathGas7To12 A + tickMathGas13To18 A + tickMathFinalBitCost A

/-- The deployed accumulator ladder, ending with the stack consumed by c81. -/
theorem tickMath_ladder_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A T p : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (A :: T :: p :: S) m G c) (gas : c + 1047 ≤ G) (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (T :: fwdStepsU A (ladderPairs Blanc.CL.TickMath.tickConsts.tail 1) p :: S)
      m G (c + tickMathLadderGas A) → Reach ⟨0x425a, ctx, t⟩ P) :
    Reach ⟨0x41a1, ctx, s⟩ P := by
  have shifts := (forks_opcodes _ fork).2
  have first := tickMathGas1To6_le A
  have second := tickMathGas7To12_le A
  have third := tickMathGas13To18_le A
  have last := tickMathFinalBitCost_le A
  refine tickMath_ladder_1_to_6 hc shifts h (by omega) room fun _ h1 => ?_
  refine tickMath_ladder_7_to_12 hc shifts h1 (by omega) room fun _ h2 => ?_
  refine tickMath_ladder_13_to_18 hc shifts h2 (by omega) room fun _ h3 => ?_
  refine tickMath_finalBit_forward hc shifts h3 (by omega) room fun t ht => k t ?_
  have charge : c + tickMathGas1To6 A + tickMathGas7To12 A + tickMathGas13To18 A +
      tickMathFinalBitCost A = c + tickMathLadderGas A := by
    unfold tickMathLadderGas
    omega
  simpa only [tickMathLadderPairs, fwdStepsU, List.foldl_append, List.foldl_cons, List.foldl_nil]
    using (charge ▸ ht)

/-- Exact nominal gas from c81 at 0x425a through the dynamic return jump. -/
def tickMathReturnGas (T : U256) : Nat :=
  if U256.sltCheck 0 T = 0 then 40 else 60

theorem tickMathReturnGas_eq (T : U256) :
    tickMathReturnGas T = if 0 < T.toInt then 60 else 40 := by
  have zeroSigned : (0 : U256).toInt = 0 := by decide
  by_cases pos : 0 < T.toInt
  · have set : U256.sltCheck 0 T ≠ 0 := U256.sltCheck_ne_zero_iff.mpr (by rwa [zeroSigned])
    simp only [tickMathReturnGas, ite_eq_right set, ite_eq_left pos]
  · have clear : U256.sltCheck 0 T = 0 := U256.sltCheck_eq_zero_iff.mpr (by rwa [zeroSigned])
    simp only [tickMathReturnGas, ite_eq_left clear, ite_eq_right pos]

theorem tickMathReturnGas_le (T : U256) : tickMathReturnGas T ≤ 60 := by
  unfold tickMathReturnGas
  split <;> omega

private def tickMathRoundWord (p : U256) : U256 :=
  (p + Bytes.toU256 [255, 255, 255, 255]) >>> (Bytes.toU256 [32]).toNat

/-- The exact price word left by c81/c82 from the signed tick and ladder accumulator. -/
def tickMathTerminalWord (T p : U256) : U256 :=
  tickMathRoundWord (if U256.sltCheck 0 T = 0 then p else Bytes.toU256 (List.replicate 32 255) / p)

private theorem tickMath_round_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {p ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (p :: 0xffffffff :: ret :: S) m G c)
    (dest : jumpdestOk code ret.toNat = true) (gas : c + 21 ≤ G) (room : S.length + 4 < 1024)
    (k : ∀ t, Sh W t (tickMathRoundWord p :: S) m G (c + 21) → Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x4261, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x4261) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.bin hc (pc := 0x4262) (op := .add) rfl (GasUnlock.nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (p + Bytes.toU256 [255, 255, 255, 255]) rfl
    (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x4263) [0x20] (by decide) (GasUnlock.nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) (Bytes.toU256 [32])
    (c + 7) rfl (by omega) fun _ h7 => ?_
  refine h7.shrv hc (pc := 0x4265) (GasUnlock.nextAt_trie (by decide +kernel)) shifts
    (by omega) (by simp only [List.length_cons]; omega) (tickMathRoundWord p) rfl
    (c + 10) (by omega) fun _ h10 => ?_
  refine h10.swap hc (pc := 0x4266) 0 (S' := ret :: tickMathRoundWord p :: S)
    rfl (GasUnlock.nextAt_trie (by decide +kernel)) (by omega) (c + 13) (by omega) fun _ h13 => ?_
  exact h13.jump hc (pc := 0x4267) (GasUnlock.jumpAt_trie (by decide +kernel)) dest
    (by omega) ret.toNat (c + 21) rfl (by omega) k

/-- Execute the conditional inversion and rounding, then jump to the supplied return PC.
The inversion uses the signed tick. Both routes preserve the world, memory and stack tail. -/
theorem tickMath_terminal_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {T p ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (T :: p :: 0xffffffff :: ret :: S) m G c)
    (dest : jumpdestOk code ret.toNat = true)
    (gas : c + tickMathReturnGas T ≤ G) (room : S.length + 4 < 1024)
    (k : ∀ t, Sh W t (tickMathTerminalWord T p :: S) m G (c + tickMathReturnGas T) →
      Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x425a, ctx, s⟩ P := by
  have shifts := (forks_opcodes _ fork).2
  have testGas : c + 19 ≤ G := by
    unfold tickMathReturnGas at gas
    split at gas <;> omega
  refine h.jumpdest hc (pc := 0x425a) (GasUnlock.jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push0 hc (pc := 0x425b) (by decide) (GasUnlock.nextAt_trie (by decide +kernel))
    (forks_opcodes _ fork).1 (by omega) (by simp only [List.length_cons]; omega)
    (c + 3) (by omega) fun _ h3 => ?_
  refine h3.bin hc (pc := 0x425c) (op := .slt) rfl (GasUnlock.nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (U256.sltCheck 0 T) rfl
    (c + 6) (by omega) fun _ h6 => ?_
  refine h6.push hc (pc := 0x425d) [0x42, 0x68] (by decide) (GasUnlock.nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x4268
    (c + 9) rfl (by omega) fun _ h9 => ?_
  by_cases clear : U256.sltCheck 0 T = 0
  · simp only [tickMathReturnGas, tickMathTerminalWord, ite_eq_left clear] at gas k
    refine (h9.snd_eq clear).jumpi_fall hc (pc := 0x4260) (GasUnlock.jumpAt_trie (by decide +kernel))
      (by omega) (c + 19) (by omega) fun _ h19 => ?_
    refine tickMath_round_forward hc shifts h19 dest (by omega) room fun t ht => k t ?_
    have exactGas : c + 19 + 21 = c + 40 := by omega
    exact exactGas ▸ ht
  · simp only [tickMathReturnGas, tickMathTerminalWord, ite_eq_right clear] at gas k
    let maxWord := Bytes.toU256 (List.replicate 32 255)
    refine h9.jumpi_taken hc (pc := 0x4260) (GasUnlock.jumpAt_trie (by decide +kernel))
      clear (by decide +kernel) (by omega) 0x4268 (c + 19) rfl (by omega) fun _ h19 => ?_
    refine h19.jumpdest hc (pc := 0x4268) (GasUnlock.jumpAt_trie (by decide +kernel))
      (by omega) (c + 20) (by omega) fun _ h20 => ?_
    refine h20.push hc (pc := 0x4269) (List.replicate 32 255) (by decide +kernel)
      (GasUnlock.nextAt_trie (by decide +kernel)) (by decide +kernel)
      (by omega) (by simp only [List.length_cons]; omega) maxWord
      (c + 23) rfl (by omega) fun _ h23 => ?_
    refine h23.binLow hc (pc := 0x428a) (op := .div) rfl (GasUnlock.nextAt_trie (by decide +kernel))
      (by omega) (by simp only [List.length_cons]; omega) (maxWord / p) rfl
      (c + 28) (by omega) fun _ h28 => ?_
    refine h28.push hc (pc := 0x428b) [0x42, 0x61] (by decide) (GasUnlock.nextAt_trie (by decide +kernel))
      (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x4261
      (c + 31) rfl (by omega) fun _ h31 => ?_
    refine h31.jump hc (pc := 0x428e) (GasUnlock.jumpAt_trie (by decide +kernel))
      (by decide +kernel) (by omega) 0x4261 (c + 39) rfl (by omega) fun _ h39 => ?_
    refine tickMath_round_forward hc shifts h39 dest (by omega) room fun t ht => k t ?_
    have exactGas : c + 39 + 21 = c + 60 := by omega
    exact exactGas ▸ ht

/-- The terminal's deployed word agrees with the CL price when the preceding ladder is complete. -/
theorem tickMath_terminal_value (x : U256)
    (valid : U256.gtCheck (c164A x) (Bytes.toU256 [13, 137, 232]) = 0) {p : U256}
    (ladder : p = fwdStepsU (c164A x) (ladderPairs Blanc.CL.TickMath.tickConsts.tail 1) (c164p0 x)) :
    Blanc.CL.TickMath.getSqrtPriceAtTick (x.toInt.bmod (2 ^ 24)) =
      some (tickMathTerminalWord (c164T x) p).toNat := by
  let p20 := if U256.sltCheck (Bytes.toU256 []) (c164T x) = 0 then p
    else Bytes.toU256 (List.replicate 32 255) / p
  have zeroWord : Bytes.toU256 [] = (0 : U256) := by decide
  simpa only [tickMathTerminalWord, tickMathRoundWord, p20, zeroWord] using
    (c164_value (p20 := p20) x valid ladder rfl)

/-- The successful terminal with the specified price at the caller's return PC. -/
theorem tickMath_terminal_value_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {x p ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (c164T x :: p :: 0xffffffff :: ret :: S) m G c)
    (valid : U256.gtCheck (c164A x) (Bytes.toU256 [13, 137, 232]) = 0)
    (ladder : p = fwdStepsU (c164A x) (ladderPairs Blanc.CL.TickMath.tickConsts.tail 1) (c164p0 x))
    (dest : jumpdestOk code ret.toNat = true)
    (gas : c + tickMathReturnGas (c164T x) ≤ G) (room : S.length + 4 < 1024)
    (k : ∀ t (r : U256), Blanc.CL.TickMath.getSqrtPriceAtTick (x.toInt.bmod (2 ^ 24)) = some r.toNat →
      Sh W t (r :: S) m G (c + tickMathReturnGas (c164T x)) → Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x425a, ctx, s⟩ P :=
  tickMath_terminal_forward hc fork h dest gas room fun t ht =>
    k t _ (tickMath_terminal_value x valid ladder) ht

theorem tickMathLadderGas_le (A : U256) : tickMathLadderGas A ≤ 1047 := by
  unfold tickMathLadderGas
  have first := tickMathGas1To6_le A
  have second := tickMathGas7To12_le A
  have third := tickMathGas13To18_le A
  have last := tickMathFinalBitCost_le A
  omega

/-- Exact successful gas from the TickMath entry through the caller's return jump. -/
def tickMathGas (x : U256) : Nat :=
  90 + tickMathLadderGas (c164A x) + tickMathReturnGas (c164T x)

theorem tickMathGas_le (x : U256) : tickMathGas x ≤ 1197 := by
  have ladder := tickMathLadderGas_le (c164A x)
  have terminal := tickMathReturnGas_le (c164T x)
  unfold tickMathGas
  omega

/-- The successful deployed TickMath helper, with its price and exact gas at the supplied return PC. -/
theorem tickMath_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {x ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (x :: ret :: S) m G c)
    (valid : U256.gtCheck (c164A x) (Bytes.toU256 [13, 137, 232]) = 0)
    (dest : jumpdestOk code ret.toNat = true) (gas : c + 1197 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ t (r : U256), Blanc.CL.TickMath.getSqrtPriceAtTick (x.toInt.bmod (2 ^ 24)) = some r.toNat →
      Sh W t (r :: S) m G (c + tickMathGas x) → Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x4158, ctx, s⟩ P := by
  have ladderBound := tickMathLadderGas_le (c164A x)
  have terminalBound := tickMathReturnGas_le (c164T x)
  refine tickMath_entry_forward hc fork h valid (by omega) room fun _ h90 => ?_
  refine tickMath_ladder_forward hc fork h90 (by omega)
    (by simp only [List.length_cons]; omega) fun _ hL => ?_
  refine tickMath_terminal_value_forward hc fork hL valid rfl dest (by omega) (by omega) fun t r hr ht => ?_
  have exactGas : c + 90 + tickMathLadderGas (c164A x) + tickMathReturnGas (c164T x) =
      c + tickMathGas x := by unfold tickMathGas; omega
  exact k t r hr (exactGas ▸ ht)

end Blanc.Lift.UniswapV4.PoolManager

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

/-- The stretch of `principal_readSlot0` before its read of slot0. -/
private theorem principal_readSlot0_toRead {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {base lo up d : U256} {S : List U256}
    {P : Frame.Running → Prop}
    (R : Req ctx) (h : Sh W s (lo :: up :: d :: 0 :: S) m G c)
    (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (gas : c + 7 ≤ G) (room : S.length + 12 < 1024)
    (k : ∀ t, Sh W t (base :: lo :: up :: d :: 0 :: S) m G (c + 7) → Reach ⟨0x189c, ctx, t⟩ P) :
    Reach ⟨0x1898, ctx, s⟩ P := by
  have hc := R.code
  have inside : memorySizeAfterAccess m.size 0x80 32 = m.size := by rw [paid]; decide
  refine h.jumpdest hc (pc := 0x1898) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x1899) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x80 (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.mload hc (pc := 0x189b) (nextAt_trie (by decide +kernel)) inside
    (by omega) (by simp only [List.length_cons]; omega) base baseWord
    (c + 7) (by omega) fun _ h7 => ?_
  exact k _ h7

/-- The stretch of `principal_readSlot0` after its read of slot0. -/
private theorem principal_readSlot0_after {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {base lo up d : U256} {S : List U256}
    {P : Frame.Running → Prop}
    (R : Req ctx) (h2107 : Sh W s (sget W ctx base :: lo :: up :: d :: 0 :: S) m G c)
    (gas : c + 40 ≤ G) (room : S.length + 12 < 1024)
    (k :
      let slot0 := sget W ctx base
      let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
      let sqrtP := slot0.and mask160W
      ∀ t, Sh W t (tick :: sqrtP :: lo :: up :: d :: S) m G (c + 40) →
        Reach ⟨0x18c0, ctx, t⟩ P) :
    Reach ⟨0x189d, ctx, s⟩ P := by
  have hc := R.code
  let slot0 := sget W ctx base
  let sqrtP := slot0.and mask160W
  let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
  refine h2107.swap hc (pc := 0x189d) 2 (S' := d :: lo :: up :: slot0 :: 0 :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 3) (by omega) fun _ h2110 => ?_
  refine h2110.swap hc (pc := 0x189e) 3 (S' := 0 :: lo :: up :: slot0 :: d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 6) (by omega) fun _ h2113 => ?_
  refine h2113.pop hc (pc := 0x189f) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 8) (by omega) fun _ h2115 => ?_
  refine h2115.swap hc (pc := 0x18a0) 0 (S' := up :: lo :: slot0 :: d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 11) (by omega) fun _ h2118 => ?_
  refine h2118.swap hc (pc := 0x18a1) 1 (S' := slot0 :: lo :: up :: d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 14) (by omega) fun _ h2121 => ?_
  refine h2121.push hc (pc := 0x18a2)
    [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons]; omega)
    mask160W (c + 17) rfl (by omega) fun _ h2124 => ?_
  refine h2124.dup hc (pc := 0x18b7) 1 (v := slot0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 20) (by omega) fun _ h2127 => ?_
  refine h2127.bin hc (pc := 0x18b8) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) sqrtP rfl
    (c + 23) (by omega) fun _ h2130 => ?_
  refine h2130.swap hc (pc := 0x18b9) 0 (S' := slot0 :: sqrtP :: lo :: up :: d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 26) (by omega) fun _ h2133 => ?_
  refine h2133.push hc (pc := 0x18ba) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xa0 (c + 29) rfl (by omega) fun _ h2136 => ?_
  refine h2136.shr hc (pc := 0x18bc) (nextAt_trie (by decide +kernel)) (forks_opcodes _ R.fork).2
    (by omega) (by simp only [List.length_cons]; omega) (c + 32) (by omega) fun _ h2139 => ?_
  refine h2139.push hc (pc := 0x18bd) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    2 (c + 35) rfl (by omega) fun _ h2142 => ?_
  exact h2142.binLow hc (pc := 0x18bf) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) tick rfl
    (c + 40) (by omega) k

/-- Load slot0 in the current world and separate its price and signed tick. -/
private theorem principal_readSlot0 {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {base lo up d : U256} {S : List U256}
    {P : Frame.Running → Prop}
    (R : Req ctx) (h : Sh W s (lo :: up :: d :: 0 :: S) m G c)
    (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (gas : c + 2147 ≤ G) (room : S.length + 12 < 1024)
    (k :
      let slot0 := sget W ctx base
      let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
      let sqrtP := slot0.and mask160W
      ∀ t G', G ≤ G' → G' ≤ G + 2000 →
        Sh W t (tick :: sqrtP :: lo :: up :: d :: S) m G' (c + 2147) →
        Reach ⟨0x18c0, ctx, t⟩ P) :
    Reach ⟨0x1898, ctx, s⟩ P := by
  have hc := R.code
  refine principal_readSlot0_toRead R h paid baseWord (by omega) room fun _ h7 => ?_
  refine h7.sload hc (pc := 0x189c) (nextAt_trie (by decide +kernel)) R.fork
    (by omega) (by simp only [List.length_cons]; omega) (c + 2107) (by omega)
    fun _ G' lower upper h2107 => ?_
  exact principal_readSlot0_after R h2107 (by omega) room fun t ready => k t G' lower upper ready

/-- `principal_readSlot0` with the pool's first word already read in the frame: the read costs
`100`, so `147` gas in place of `2147`. -/
private theorem principal_readSlot0_warm {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {base lo up d : U256} {S : List U256}
    {P : Frame.Running → Prop}
    (R : Req ctx) (h : Sh W s (lo :: up :: d :: 0 :: S) m G c)
    (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (hot : (ctx.recipient, base) ∈ s.accessedStorageKeys)
    (gas : c + 147 ≤ G) (room : S.length + 12 < 1024)
    (k :
      let slot0 := sget W ctx base
      let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
      let sqrtP := slot0.and mask160W
      ∀ t, Sh W t (tick :: sqrtP :: lo :: up :: d :: S) m G (c + 147) →
        Reach ⟨0x18c0, ctx, t⟩ P) :
    Reach ⟨0x1898, ctx, s⟩ P := by
  have hc := R.code
  refine Sh.warm (pc' := 0x189c) (R := fun t => Sh W t (base :: lo :: up :: d :: 0 :: S) m G (c + 7))
    hot (fun kw => principal_readSlot0_toRead R h paid baseWord (by omega) room kw) fun _ h7 hot7 => ?_
  refine h7.sload_warm hc (pc := 0x189c) (nextAt_trie (by decide +kernel)) R.fork hot7
    (by omega) (by simp only [List.length_cons]; omega) (c + 107) (by omega) fun _ h107 => ?_
  exact principal_readSlot0_after R h107 (by omega) room k

private theorem principal_testLower {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {tick sqrtP lo up d : U256} {S : List U256}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (tick :: sqrtP :: lo :: up :: d :: S) m G c)
    (gas : c + 25 ≤ G) (room : S.length + 12 < 1024)
    (below : ∀ t, tick.toInt < lo.toInt → Sh W t (tick :: sqrtP :: lo :: up :: d :: S) m G (c + 25) →
      Reach ⟨0x18c8, ctx, t⟩ P)
    (next : ∀ t, ¬ tick.toInt < lo.toInt → Sh W t (tick :: sqrtP :: lo :: up :: d :: S) m G (c + 25) →
      Reach ⟨0x18fe, ctx, t⟩ P) :
    Reach ⟨0x18c0, ctx, s⟩ P := by
  refine h.dup hc (pc := 0x18c0) 2 (v := lo) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 3) (by omega) fun _ h3 => ?_
  refine h3.dup hc (pc := 0x18c1) 1 (v := tick) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 6) (by omega) fun _ h6 => ?_
  refine h6.bin hc (pc := 0x18c2) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.sltCheck tick lo) rfl (c + 9) (by omega) fun _ h9 => ?_
  refine h9.un hc (pc := 0x18c3) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.eqCheck (U256.sltCheck tick lo) 0) rfl (c + 12) (by omega) fun _ h12 => ?_
  refine h12.push hc (pc := 0x18c4) [0x18, 0xfe] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x18fe (c + 15) rfl (by omega) fun _ h15 => ?_
  by_cases lt : tick.toInt < lo.toInt
  · have zero : U256.eqCheck (U256.sltCheck tick lo) 0 = 0 :=
      U256.eqCheck_eq_zero_iff.mpr (U256.sltCheck_ne_zero_iff.mpr lt)
    exact (h15.snd_eq zero).jumpi_fall hc (pc := 0x18c7) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 25) (by omega) fun t h25 => below t lt h25
  · have slt : U256.sltCheck tick lo = 0 := U256.sltCheck_eq_zero_iff.mpr lt
    have nonzero : U256.eqCheck (U256.sltCheck tick lo) 0 ≠ 0 :=
      U256.eqCheck_ne_zero_iff.mpr slt
    exact h15.jumpi_taken hc (pc := 0x18c7) (jumpAt_trie (by decide +kernel)) nonzero
      (by decide +kernel) (by omega) 0x18fe (c + 25) rfl (by omega) fun t h25 => next t lt h25

private theorem principal_testUpper {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {tick sqrtP lo up d : U256} {S : List U256}
    {P : Frame.Running → Prop}
    (R : Req ctx) (h : Sh W s (tick :: sqrtP :: lo :: up :: d :: S) m G c)
    (gas : c + 34 ≤ G) (room : S.length + 12 < 1024)
    (inside : ∀ t, tick.toInt < up.toInt → Sh W t (up :: lo :: sqrtP :: d :: S) m G (c + 34) →
      Reach ⟨0x190a, ctx, t⟩ P)
    (above : ∀ t, ¬ tick.toInt < up.toInt → Sh W t (up :: lo :: sqrtP :: d :: S) m G (c + 34) →
      Reach ⟨0x19a9, ctx, t⟩ P) :
    Reach ⟨0x18fe, ctx, s⟩ P := by
  have hc := R.code
  refine h.jumpdest hc (pc := 0x18fe) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := 0x18ff) 2 (S' := up :: sqrtP :: lo :: tick :: d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.dup hc (pc := 0x1900) 0 (v := up) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 7) (by omega) fun _ h7 => ?_
  refine h7.swap hc (pc := 0x1901) 1 (S' := sqrtP :: up :: up :: lo :: tick :: d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.swap hc (pc := 0x1902) 3 (S' := tick :: up :: up :: lo :: sqrtP :: d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 13) (by omega) fun _ h13 => ?_
  refine h13.bin hc (pc := 0x1903) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.sltCheck tick up) rfl (c + 16) (by omega) fun _ h16 => ?_
  refine h16.push0 hc (pc := 0x1904) (by decide) (nextAt_trie (by decide +kernel)) (forks_opcodes _ R.fork).1
    (by omega) (by simp only [List.length_cons]; omega) (c + 18) (by omega) fun _ h18 => ?_
  refine h18.bin hc (pc := 0x1905) (op := .eq) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.eqCheck 0 (U256.sltCheck tick up)) rfl (c + 21) (by omega) fun _ h21 => ?_
  refine h21.push hc (pc := 0x1906) [0x19, 0xa9] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x19a9 (c + 24) rfl (by omega) fun _ h24 => ?_
  by_cases lt : tick.toInt < up.toInt
  · have zero : U256.eqCheck 0 (U256.sltCheck tick up) = 0 :=
      U256.eqCheck_eq_zero_iff.mpr (U256.sltCheck_ne_zero_iff.mpr lt).symm
    exact (h24.snd_eq zero).jumpi_fall hc (pc := 0x1909) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 34) (by omega) fun t h34 => inside t lt h34
  · have slt : U256.sltCheck tick up = 0 := U256.sltCheck_eq_zero_iff.mpr lt
    have nonzero : U256.eqCheck 0 (U256.sltCheck tick up) ≠ 0 :=
      U256.eqCheck_ne_zero_iff.mpr slt.symm
    exact h24.jumpi_taken hc (pc := 0x1909) (jumpAt_trie (by decide +kernel)) nonzero
      (by decide +kernel) (by omega) 0x19a9 (c + 34) rfl (by omega) fun t h34 => above t lt h34

/-- The zero and nonzero principal paths share this initial jump setup. -/
theorem principal_deltaBranchHead {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {head lo up d : U256} {S : List U256}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (head :: lo :: up :: d :: 0 :: S) m G c)
    (gas : c + 17 ≤ G) (room : S.length + 12 < 1024)
    (k : ∀ t, Sh W t (0x1898 :: U256.signextend 0xf d :: lo :: up :: d :: 0 :: S) m G (c + 17) →
      Reach ⟨0x179d, ctx, t⟩ P) :
    Reach ⟨0x1794, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x1794) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.pop hc (pc := 0x1795) (nextAt_trie (by decide +kernel))
    (by omega) (c + 3) (by omega) fun _ h3 => ?_
  refine h3.dup hc (pc := 0x1796) 2 (v := d) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 6) (by omega) fun _ h6 => ?_
  refine h6.push hc (pc := 0x1797) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xf (c + 9) rfl (by omega) fun _ h9 => ?_
  refine h9.binLow hc (pc := 0x1799) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.signextend 0xf d) rfl (c + 14) (by omega) fun _ h14 => ?_
  exact h14.push hc (pc := 0x179a) [0x18, 0x98] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1898 (c + 17) rfl (by omega) k

/-- Route a nonzero change by the pool's current tick. The single SLOAD
is charged as cold in the nominal count and adjusts the budget if warm.
The continuations receive the actual slot0-derived values in the current
world, with exact and unchanged caller memory. -/
theorem principal_nonzero_route {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {base head lo up d : U256} {S : List U256}
    {P : Frame.Running → Prop}
    (R : Req ctx) (h : Sh W s (head :: lo :: up :: d :: 0 :: S) m G c)
    (nonzero : U256.signextend 0xf d ≠ 0)
    (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (gas : c + 2233 ≤ G) (room : S.length + 12 < 1024)
    (below :
      let slot0 := sget W ctx base
      let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
      let sqrtP := slot0.and mask160W
      ∀ t G', G ≤ G' → G' ≤ G + 2000 → tick.toInt < lo.toInt →
        Sh W t (tick :: sqrtP :: lo :: up :: d :: S) m G' (c + 2199) →
        Reach ⟨0x18c8, ctx, t⟩ P)
    (inside :
      let slot0 := sget W ctx base
      let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
      let sqrtP := slot0.and mask160W
      ∀ t G', G ≤ G' → G' ≤ G + 2000 → ¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
        Sh W t (up :: lo :: sqrtP :: d :: S) m G' (c + 2233) →
        Reach ⟨0x190a, ctx, t⟩ P)
    (above :
      let slot0 := sget W ctx base
      let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
      let sqrtP := slot0.and mask160W
      ∀ t G', G ≤ G' → G' ≤ G + 2000 → ¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
        Sh W t (up :: lo :: sqrtP :: d :: S) m G' (c + 2233) →
        Reach ⟨0x19a9, ctx, t⟩ P) :
    Reach ⟨0x1794, ctx, s⟩ P := by
  refine principal_deltaBranchHead R.code h (by omega) room fun _ h17 => ?_
  refine h17.jumpi_taken R.code (pc := 0x179d) (jumpAt_trie (by decide +kernel)) nonzero
    (by decide +kernel) (by omega) 0x1898 (c + 27) rfl (by omega) fun _ h27 => ?_
  refine principal_readSlot0 R h27 paid baseWord (by omega) room fun _ G' lower upper loaded => ?_
  have h2174 := loaded.regas (G' := G') (c' := c + 2174) (by omega) (by omega)
  refine principal_testLower R.code h2174 (by omega) room ?_ ?_
  · intro t lt ready
    exact below t G' lower upper lt
      (ready.regas (G' := G') (c' := c + 2199) (by omega) (by omega))
  · intro _ ge ready
    have h2199 := ready.regas (G' := G') (c' := c + 2199) (by omega) (by omega)
    refine principal_testUpper R h2199 (by omega) room ?_ ?_
    · intro t lt last
      exact inside t G' lower upper ge lt
        (last.regas (G' := G') (c' := c + 2233) (by omega) (by omega))
    · intro t noLt last
      exact above t G' lower upper ge noLt
        (last.regas (G' := G') (c' := c + 2233) (by omega) (by omega))

/-- **The principal's route by the price's side, priced**: `principal_nonzero_route` with the
pool's first word already read in the frame (the head reads it at `0x3577`, `head_walk_mark`), so
its read here at `0x189c` costs `100`: `233` gas to each branch in place of `2233` (`199` in place
of `2199` below). -/
theorem principal_nonzero_route_priced {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {base head lo up d : U256} {S : List U256}
    {P : Frame.Running → Prop}
    (R : Req ctx) (h : Sh W s (head :: lo :: up :: d :: 0 :: S) m G c)
    (nonzero : U256.signextend 0xf d ≠ 0)
    (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (hot : (ctx.recipient, base) ∈ s.accessedStorageKeys)
    (gas : c + 233 ≤ G) (room : S.length + 12 < 1024)
    (below :
      let slot0 := sget W ctx base
      let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
      let sqrtP := slot0.and mask160W
      ∀ t G', G ≤ G' → G' ≤ G + 0 → tick.toInt < lo.toInt →
        Sh W t (tick :: sqrtP :: lo :: up :: d :: S) m G' (c + 199) →
        Reach ⟨0x18c8, ctx, t⟩ P)
    (inside :
      let slot0 := sget W ctx base
      let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
      let sqrtP := slot0.and mask160W
      ∀ t G', G ≤ G' → G' ≤ G + 0 → ¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
        Sh W t (up :: lo :: sqrtP :: d :: S) m G' (c + 233) →
        Reach ⟨0x190a, ctx, t⟩ P)
    (above :
      let slot0 := sget W ctx base
      let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
      let sqrtP := slot0.and mask160W
      ∀ t G', G ≤ G' → G' ≤ G + 0 → ¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
        Sh W t (up :: lo :: sqrtP :: d :: S) m G' (c + 233) →
        Reach ⟨0x19a9, ctx, t⟩ P) :
    Reach ⟨0x1794, ctx, s⟩ P := by
  refine Sh.warm (pc' := 0x1898) (R := fun t => Sh W t (lo :: up :: d :: 0 :: S) m G (c + 27)) hot
    (fun kw => principal_deltaBranchHead R.code h (by omega) room fun _ h17 =>
      h17.jumpi_taken R.code (pc := 0x179d) (jumpAt_trie (by decide +kernel)) nonzero
        (by decide +kernel) (by omega) 0x1898 (c + 27) rfl (by omega) kw) fun _ h27 hot27 => ?_
  refine principal_readSlot0_warm R h27 paid baseWord hot27 (by omega) room fun _ loaded => ?_
  have h174 := loaded.regas (G' := G) (c' := c + 174) (by omega) (by omega)
  refine principal_testLower R.code h174 (by omega) room ?_ ?_
  · intro t lt ready
    exact below t G (Nat.le_refl _) (by omega) lt
      (ready.regas (G' := G) (c' := c + 199) (by omega) (by omega))
  · intro _ ge ready
    have h199 := ready.regas (G' := G) (c' := c + 199) (by omega) (by omega)
    refine principal_testUpper R h199 (by omega) room ?_ ?_
    · intro t lt last
      exact inside t G (Nat.le_refl _) (by omega) ge lt
        (last.regas (G' := G) (c' := c + 233) (by omega) (by omega))
    · intro t noLt last
      exact above t G (Nat.le_refl _) (by omega) ge noLt
        (last.regas (G' := G) (c' := c + 233) (by omega) (by omega))

end Blanc.Lift.UniswapV4.PoolManager.GasModify

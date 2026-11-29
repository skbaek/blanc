import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityPrincipal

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

end Blanc.Lift.UniswapV4.PoolManager

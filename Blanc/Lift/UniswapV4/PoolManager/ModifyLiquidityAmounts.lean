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

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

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
  let slot0 := sget W ctx base
  let sqrtP := slot0.and mask160W
  let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
  have inside : memorySizeAfterAccess m.size 0x80 32 = m.size := by rw [paid] <;> decide
  refine h.jumpdest hc (pc := 0x1898) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x1899) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x80 (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.mload hc (pc := 0x189b) (nextAt_trie (by decide +kernel)) inside
    (by omega) (by simp only [List.length_cons]; omega) base baseWord
    (c + 7) (by omega) fun _ h7 => ?_
  refine h7.sload hc (pc := 0x189c) (nextAt_trie (by decide +kernel)) R.fork
    (by omega) (by simp only [List.length_cons]; omega) (c + 2107) (by omega)
    fun _ G' lower upper h2107 => ?_
  refine h2107.swap hc (pc := 0x189d) 2 (S' := d :: lo :: up :: slot0 :: 0 :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 2110) (by omega) fun _ h2110 => ?_
  refine h2110.swap hc (pc := 0x189e) 3 (S' := 0 :: lo :: up :: slot0 :: d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 2113) (by omega) fun _ h2113 => ?_
  refine h2113.pop hc (pc := 0x189f) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 2115) (by omega) fun _ h2115 => ?_
  refine h2115.swap hc (pc := 0x18a0) 0 (S' := up :: lo :: slot0 :: d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 2118) (by omega) fun _ h2118 => ?_
  refine h2118.swap hc (pc := 0x18a1) 1 (S' := slot0 :: lo :: up :: d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 2121) (by omega) fun _ h2121 => ?_
  refine h2121.push hc (pc := 0x18a2)
    [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons]; omega)
    mask160W (c + 2124) rfl (by omega) fun _ h2124 => ?_
  refine h2124.dup hc (pc := 0x18b7) 1 (v := slot0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 2127) (by omega) fun _ h2127 => ?_
  refine h2127.bin hc (pc := 0x18b8) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) sqrtP rfl
    (c + 2130) (by omega) fun _ h2130 => ?_
  refine h2130.swap hc (pc := 0x18b9) 0 (S' := slot0 :: sqrtP :: lo :: up :: d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 2133) (by omega) fun _ h2133 => ?_
  refine h2133.push hc (pc := 0x18ba) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xa0 (c + 2136) rfl (by omega) fun _ h2136 => ?_
  refine h2136.shr hc (pc := 0x18bc) (nextAt_trie (by decide +kernel)) (forks_opcodes _ R.fork).2
    (by omega) (by simp only [List.length_cons]; omega) (c + 2139) (by omega) fun _ h2139 => ?_
  refine h2139.push hc (pc := 0x18bd) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    2 (c + 2142) rfl (by omega) fun _ h2142 => ?_
  exact h2142.binLow hc (pc := 0x18bf) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) tick rfl
    (c + 2147) (by omega) fun t ready => k t G' lower upper ready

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

end Blanc.Lift.UniswapV4.PoolManager.GasModify
